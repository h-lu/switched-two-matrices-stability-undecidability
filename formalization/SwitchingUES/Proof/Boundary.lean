module

public import SwitchingUES.Proof.Axes

/-! An isotropic clock gives a spectrum with just one sign. A driven motion of this form with zero energy must vanish. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


def high (p : Phase) : Matrix (Ax n) (Upper n k) ℂ :=
  Matrix.of fun a i => B.U.stateAt (upper i) p a

def low (p : Phase) : Matrix (Ax n) (Lower n k) ℂ :=
  Matrix.of fun a i => B.U.stateAt (lower i) p a

def waveTop (p : Phase) := B.U.stateAt (markerPoly n) p

theorem high_move (p : Phase) (t : ℝ) (c : Upper n k → ℂ) :
    (B.high (p.move t)).mulVec c =
      B.U.state (jets t (combine c (wave p ∘ upper))) := by
  rw [jets_combine,map_sum]
  funext a
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high,Matrix.of_apply,Bank.at_move,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem high_scale (p : Phase) (s : ℂ) (a : Ax n) (i : Upper n k) :
    B.high (s • p) a i = s ^ degree i * B.high p a i := by
  simp only [high,Matrix.of_apply,Bank.at_start,upper_scale,jets_smul,map_smul,
    Pi.smul_apply,smul_eq_mul]

theorem high_full (hp : p.axis) (t : ℝ) : Apart (B.high (p.move t)) := by
  obtain ⟨d,hd,h⟩ := hp.dir
  have nz : d ≠ 0 := by omega
  have inj : Function.Injective (fun i : Upper n k => d * (degree i:ℤ)) :=
    fun _ _ he => degree_distinct B.big (by exact_mod_cast mul_left_cancel₀ nz he)
  intro c a he
  rw [high_move,jets_combine,map_sum] at he
  exact axis_independent B.U inj (upper_count B.big) _ (axis_columns _ _ h) _
    c a (by simpa only [Function.comp_apply,map_smul] using he)

theorem split_high (p : Phase) (x : Upper n k → ℂ) :
    (B.high p).mulVec x =
      x none • B.waveTop p + (B.low p).mulVec (x ∘ some) := by
  funext i
  rw [Matrix.mulVec,dotProduct,Fintype.sum_option,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_comm _ (x none)]
  rfl

theorem low_full (hp : p.axis) : Function.Injective (B.low p).mulVec := by
  intro x y e
  have he : Function.Injective (B.high p).mulVec := by
    simpa using (B.high_full hp 0).injective
  let add (x : Lower n k → ℂ) (i : Upper n k) := i.elim 0 x
  have u : add x = add y := by
    apply he
    rw [split_high,split_high]
    change (0:ℂ) • B.waveTop p + (B.low p).mulVec x =
      (0:ℂ) • B.waveTop p + (B.low p).mulVec y
    rw [e]
  exact funext fun i => congrFun u (some i)

theorem no_top (hp : p.axis) {a : ℂ} {x : Lower n k → ℂ}
    (e : a • B.waveTop p = (B.low p).mulVec x) : a = 0 := by
  have h : Apart (B.high p) := by simpa using B.high_full hp 0
  let y (i : Upper n k) := i.elim a (-x)
  have u : (B.high p).mulVec y = (0:ℂ) • pin := by
    rw [split_high,zero_smul]
    change a • B.waveTop p + (B.low p).mulVec (-x) = _
    rw [e,Matrix.mulVec_neg,add_neg_cancel]
  exact congrFun (h _ _ u) none

theorem high_driven (p : Phase) (i : Upper n k) :
    Driven B.U (fun t a => B.high (p.move t) a i) := by
  simp only [high,Matrix.of_apply,Bank.at_move]
  exact bank_driven _ _

theorem axis_zero (hp : p.axis) (hx : Flight B.U v x z)
    (he : energy (x 0) (z 0) = 0)
    (h : ∀ r : ℝ, 0 ≤ r → ∃ a, x r = (B.high (p.move r)).mulVec a) :
    x 0 = 0 ∧ z 0 = 0 := by
  obtain ⟨c,hc⟩ := locally_fixed (M := fun r => B.high (p.move r)) one_pos
    hx.driven (B.high_driven p) (Eventually.of_forall (B.high_full hp))
    ((lt_mem_nhds one_pos).mono fun r hr => h r hr.le)
  let f := combine c (wave p ∘ upper)
  obtain ⟨d,hd,hp⟩ := hp.dir
  choose a ha ea using (axis_columns (n := n) (k := k) _ _ hp)
  have b (i : Upper n k) : Band (wave p (upper i)) B.U.N := by
    rw [ea,B.span]
    exact Band.atom (by have e := degree_range B.big i; rcases hd with rfl|rfl <;> simp <;> omega) _
  have s : Signal B.U v 1 x z f :=
    ⟨one_pos,hx,Band.combine _ _ b, by simpa only [high_move] using hc⟩
  have hz (j : ℤ) (hj : d*j ≤ 0) : f.coeff j = 0 := by
    rw [show f = combine c (wave p ∘ upper) from rfl,combine,
      AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply,Function.comp_apply,ea,mono_coeff,
      ite_eq_right (by
        have e := degree_range B.big i
        rcases hd with rfl|rfl <;> simp at * <;> omega),smul_zero]
  have z0 := hz 0 (by simp)
  have ef : f = 0 := by
    by_contra e
    rcases hd with rfl|rfl
    · obtain ⟨i,hl,hi⟩ := lowest e
      exact hi (hz i (by simpa using (s.neg hl hi z0).le))
    · obtain ⟨i,ht,hi⟩ := highest e
      exact hi (hz i (by simpa using (s.pos ht hi z0).le))
  have eu := s.eq.self_of_nhds
  have b0 : jets 1 0 = 0 := by funext i; simp [jets]
  rw [ef,b0,map_zero] at eu
  have hz := (hx.fixed (show (0:ℝ) ≤ 1 by norm_num)).trans he
  rw [energy,eu] at hz
  simp [dot] at hz
  exact hx.vanish zero_le_one eu hz 0 le_rfl

end Setup
end SwitchingUES.Waves
