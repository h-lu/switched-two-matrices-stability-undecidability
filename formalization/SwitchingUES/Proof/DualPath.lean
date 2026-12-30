module

public import SwitchingUES.Proof.AxisTests

/-! Real and imaginary solutions of the same affine pencil, including their product evolution on rectangular arrays. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {I J : Type} {A : FieldOp I} {C : FieldOp J} {v : Law}
    {x : ℝ → I → ℂ} {y : ℝ → J → ℂ}

def reVec (x : I → ℂ) (i : I) := (x i).re
def imVec (x : I → ℂ) (i : I) := (x i).im

structure Duo (A : FieldOp I) (v : Law) (x : ℝ → I → ℂ) : Prop where
  real : Motion A v (fun t => reVec (x t))
  imag : Motion A v (fun t => imVec (x t))

def kron (A : FieldOp I) (C : FieldOp J) : FieldOp (I × J) :=
  fun r u i => A r (fun a => u (a,i.2)) i.1 + C r (fun b => u (i.1,b)) i.2

variable [Fintype I] [Fintype J]

theorem kron_pencil (h : Pencil A) (k : Pencil C) : Pencil (kron A C) :=
  fun i => ((h i.1).restrict (fun a => (a,i.2))).add ((k i.2).restrict (fun b => (i.1,b)))

theorem kron_skew (h : ∀ r l, ∑ i, l i * A r l i = 0)
    (k : ∀ r l, ∑ j, l j * C r l j = 0) (r) (u) :
    ∑ i, u i * kron A C r u i = 0 := by
  simp only [Fintype.sum_prod_type,kron,mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => u (i,j) * A r (fun a => u (a,j)) i)]
  have e (j) := h r (fun i => u (i,j))
  have f (i) := k r (fun j => u (i,j))
  simp only [e,f,Finset.sum_const_zero,zero_add]

theorem kron_motion {a : ℝ → Vec I} {b : ℝ → Vec J}
    (h : Pencil A) (k : Pencil C) (ha : Motion A v a) (hb : Motion C v b) :
    Motion (kron A C) v (fun t i => a t i.1 * b t i.2) := by
  refine ⟨fun i => (ha.ac i.1).mul (hb.ac i.2),?_⟩
  filter_upwards [ha.der,hb.der] with t ht hu
  intro i
  have e : (fun j => a t j * b t i.2) = b t i.2 • a t :=
    funext fun _ => mul_comm _ _
  have f : (fun j => a t i.1 * b t j) = a t i.1 • b t := rfl
  simp only [kron,e,f,(h i.1).scale,(k i.2).scale]
  convert (ht i.1).mul (hu i.2) using 1
  ring

theorem Duo.kron (h : Pencil A) (k : Pencil C) (hx : Duo A v x) (hy : Duo C v y) :
    Duo (Waves.kron A C) v (fun t i => x t i.1 * y t i.2) := by
  constructor
  · have u := add_motion (kron_pencil h k) (kron_motion h k hx.real hy.real)
      ((kron_motion h k hx.imag hy.imag).scale (kron_pencil h k) (-1))
    unfold reVec
    simpa only [reVec,imVec,Complex.mul_re,sub_eq_add_neg,
      Pi.add_def,Pi.smul_def,smul_eq_mul,neg_one_mul] using u
  · have u := add_motion (kron_pencil h k) (kron_motion h k hx.real hy.imag)
      (kron_motion h k hx.imag hy.real)
    unfold imVec
    simpa only [reVec,imVec,Complex.mul_im,Pi.add_def] using u

omit [Fintype I] in
theorem Duo.reg (h : Duo A v x) (i : I) : CReg (fun t => x t i) :=
  fun T ht => combine_ac (h.real.ac i T ht) (h.imag.ac i T ht)

theorem re_translate (U : Matrix I I ℝ) (x : I → ℂ) :
    reVec (translate U x) = U.mulVec (reVec x) := by
  funext i; simp [reVec,translate,Matrix.mulVec,dotProduct]

theorem im_translate (U : Matrix I I ℝ) (x : I → ℂ) :
    imVec (translate U x) = U.mulVec (imVec x) := by
  funext i; simp [imVec,translate,Matrix.mulVec,dotProduct]

theorem translate_add (U : Matrix I I ℝ) (x y : I → ℂ) :
    translate U (x+y) = translate U x + translate U y := by
  funext i; simp [translate,mul_add,Finset.sum_add_distrib]

theorem translate_start [DecidableEq I] (x : I → ℂ) : translate 1 x = x := by
  funext i; simp [translate,Matrix.one_apply,apply_ite,ite_mul]

variable [Nonempty I]

theorem Duo.unique (h : Pencil A) (hv : Control v) (hx : Duo A v x)
    {t : ℝ} (ht : 0 ≤ t) : translate (Pencil.evolve A v t) (x 0) = x t := by
  have e := h.unique hv hx.real ht
  have f := h.unique hv hx.imag ht
  rw [← re_translate] at e
  rw [← im_translate] at f
  exact funext fun i => Complex.ext (congrFun e.symm i) (congrFun f.symm i)

theorem solve_duo (h : Pencil A) (hv : Control v) (a : I → ℂ) :
    Duo A v (fun t => translate (Pencil.evolve A v t) a) := by
  constructor
  · simp only [re_translate]
    exact h.solve hv _
  · simp only [im_translate]
    exact h.solve hv _

end SwitchingUES.Waves
