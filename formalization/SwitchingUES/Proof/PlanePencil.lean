module

public import SwitchingUES.Proof.DualPath

/-! The real plane-bank and clock pencils and the equivalence of their component equations with complex flight. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {n : ℕ} {U : Bank n} {v : Law} {x : PathP n} {z : Trace} {t : ℝ}

def Bank.left (U : Bank n) : FieldOp (LeftIx n) := fun r u i =>
  i.elim 0 (fun j => j.elim (-(r * U.chain.obs (u ∘ cell)))
    (U.chain.drive r (u ∘ cell) (u zcell)))

def tick : FieldOp RightIx := fun _ u j =>
  j.elim 0 (fun b => if b then u (some false) else -u (some true))

def Bank.grid (U : Bank n) := kron U.left tick

theorem Bank.left_aff (U : Bank n) : Pencil U.left := by
  rintro (_|(_|i))
  · exact .const .zero
  · exact (U.chain.aff_obs cell).neg
  · exact U.chain.aff_drive cell zcell i

theorem tick_aff : Pencil tick := by
  rintro (_|(_|_))
  · exact .const .zero
  · exact .const (.neg (.get (some true)))
  · exact .const (.get (some false))

theorem Bank.grid_aff (U : Bank n) : Pencil U.grid := kron_pencil U.left_aff tick_aff

theorem Bank.left_skew (U : Bank n) (r : ℝ) (u : Vec (LeftIx n)) :
    ∑ i, u i * U.left r u i = 0 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  change u none * 0 + (u zcell * -(r * U.chain.obs (u ∘ cell)) +
    ∑ j, (u ∘ cell) j * U.chain.drive r (u ∘ cell) (u zcell) j) = 0
  rw [U.chain.balance]; ring

theorem tick_skew (r : ℝ) (u : Vec RightIx) : ∑ j, u j * tick r u j = 0 := by
  simp [tick,Fintype.sum_option]; ring

theorem Bank.grid_skew (U : Bank n) (r : ℝ) (u : Vec (GridIx n)) :
    ∑ i, u i * U.grid r u i = 0 := kron_skew U.left_skew tick_skew r u

def Bank.lhsD (U : Bank n) (r : ℝ) (x : Ax n → ℂ) (z : ℂ) :=
  lhs 0 (U.dr r x z) (-((r:ℂ)*sense x))

theorem Bank.obs_eq (U : Bank n) (p : Vec (Ax n)) :
    U.chain.obs p = ∑ i, p (i,false) := by
  simp [Chain.obs,chain,Fintype.sum_prod_type]

theorem Bank.left_eq (U : Bank n) (r : ℝ) (l : LeftIx n → ℂ) (i : LeftIx n) :
    (U.lhsD r (l ∘ cell) (l zcell) i).re = U.left r (reVec l) i ∧
    (U.lhsD r (l ∘ cell) (l zcell) i).im = U.left r (imVec l) i := by
  rcases i with _|(_|⟨i,_|_⟩)
  · exact ⟨Complex.zero_re,Complex.zero_im⟩
  · change (-((r:ℂ)*sense (l ∘ cell))).re = -(r * U.chain.obs (reVec l ∘ cell)) ∧
      (-((r:ℂ)*sense (l ∘ cell))).im = -(r * U.chain.obs (imVec l ∘ cell))
    simp [obs_eq,sense,reVec,imVec]
  all_goals simp [lhsD,lhs,left,Chain.drive,chain,dr,rotate,pin,cell,zcell,reVec,imVec]

theorem Flight.duo (hx : Flight U v x z) (h : ℂ) :
    Duo U.left v (fun t => lhs h (x t) (z t)) := by
  have reg (i : LeftIx n) : CReg (fun t => lhs h (x t) (z t) i) := by
    rcases i with _|(_|i)
    · exact .const _
    · exact hx.pz
    · exact hx.px i
  have e : ∀ᵐ t ∂time, ∀ i, HasDerivAt (fun r => lhs h (x r) (z r) i)
      (U.lhsD (v t) (x t) (z t) i) t := by
    filter_upwards [hx.dx,hx.dz] with t ht hz
    rintro (_|(_|i))
    · exact hasDerivAt_const _ _
    · exact hz
    · exact ht i
  constructor
  · refine ⟨fun i => (reg i).re,?_⟩
    filter_upwards [e] with t ht
    intro i
    rw [← (U.left_eq _ _ _).1]
    exact real_der (ht i)
  · refine ⟨fun i => (reg i).im,?_⟩
    filter_upwards [e] with t ht
    intro i
    rw [← (U.left_eq _ _ _).2]
    exact imag_der (ht i)

theorem parts_der {f : Trace} {p : ℂ}
    (hr : HasDerivAt (fun r => (f r).re) p.re t) (hi : HasDerivAt (fun r => (f r).im) p.im t) :
    HasDerivAt f p t := by
  simpa only [Pi.add_def,Complex.re_add_im] using hr.ofReal_comp.add (hi.ofReal_comp.mul_const Complex.I)

theorem duo_flight {l : ℝ → LeftIx n → ℂ} (h : Duo U.left v l) :
    Flight U v (fun r => l r ∘ cell) (fun r => l r zcell) := by
  have e : ∀ᵐ t ∂time, ∀ i, HasDerivAt (fun r => l r i)
      (U.lhsD (v t) (l t ∘ cell) (l t zcell) i) t := by
    filter_upwards [h.real.der,h.imag.der] with t hr hi
    intro i
    apply parts_der
    · rw [(U.left_eq _ _ _).1]
      exact hr i
    · rw [(U.left_eq _ _ _).2]
      exact hi i
  exact ⟨fun i => h.reg (cell i),h.reg zcell,e.mono fun _ ht i => ht (cell i),
    e.mono fun _ ht => ht zcell⟩

theorem Bank.fly (U : Bank n) (hv : Control v) (p : Ax n → ℂ) (c : ℂ) :
    ∃ x z, Flight U v x z ∧ x 0 = p ∧ z 0 = c := by
  have he := duo_flight (U := U) (solve_duo U.left_aff hv (lhs 0 p c))
  refine ⟨_,_,he,?_,?_⟩ <;> rw [U.left_aff.start hv,translate_start] <;> rfl

end SwitchingUES.Waves
