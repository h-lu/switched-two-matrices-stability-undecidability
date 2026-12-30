module

public import SwitchingUES.Proof.TensorFlow
public import SwitchingUES.Proof.LiftScale

/-! Tensor product transition on all initial vectors, including nonsymmetric arrays. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils Filter MeasureTheory
open scoped Classical

variable [Fintype I] {A : FieldOp I} {v : Law} {x y : ℝ → Vec I}

theorem aff_plus {f : ℝ → Vec I → ℝ} (hf : Aff f) (r : ℝ) (a b : Vec I) :
    f r (a+b) = f r a + f r b := by
  obtain ⟨f,g,hf,hg,e⟩ := hf
  rw [e,e,e,hf.plus,hg.plus]
  ring

theorem add_motion (ha : Pencil A) (hx : Motion A v x) (hy : Motion A v y) :
    Motion A v (fun t => x t + y t) := by
  refine ⟨fun i => (hx.ac i).add (hy.ac i),?_⟩
  filter_upwards [hx.der,hy.der] with t ht hu
  intro i
  rw [aff_plus (ha i)]
  exact (ht i).add (hu i)

theorem sum_motion (ha : Pencil A) (s : Finset J) (x : J → ℝ → Vec I)
    (hx : ∀ j, Motion A v (x j)) :
    Motion A v (fun t => ∑ j ∈ s, x j t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => AC.zero,Eventually.of_forall fun t i => ?_⟩
    rw [(ha i).at_zero]
    exact hasDerivAt_const _ _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact add_motion ha (hx j) ih

theorem expand_one [DecidableEq I] (T : Tensor n I) : expand 1 T = T := by
  funext w
  unfold expand
  rw [Finset.sum_eq_single w]
  · simp
  · intro a _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]),zero_mul]
  · simp

variable [Nonempty I]

theorem expand_motion (ha : Pencil A) (hv : Control v) (T : Tensor n I) :
    Motion (tensor A n) v (fun t => expand (Pencil.evolve A v t) T) := by
  let f (z : Tuple n I) (i : Fin n) (t : ℝ) := (Pencil.evolve A v t).col (z i)
  have hf (z i) : Motion A v (f z i) := by
    simpa only [Matrix.mulVec_single_one] using ha.solve hv (Pi.single (z i) 1)
  have he : (fun t => expand (Pencil.evolve A v t) T) =
      fun t => ∑ z, T z • multi (fun i => f z i t) := by
    funext t w
    simp only [expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,multi,f,Matrix.col_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact sum_motion (tensor_aff ha n) _ _ (fun z =>
    (multi_motion ha (f z) (hf z)).scale (tensor_aff ha n) _)

theorem transition (ha : Pencil A) (hv : Control v) {y : ℝ → Tensor n I}
    (hy : Motion (tensor A n) v y) {t : ℝ} (ht : 0 ≤ t) :
    y t = expand (Pencil.evolve A v t) (y 0) := by
  have he := (tensor_aff ha n).unique hv (expand_motion ha hv (y 0)) ht
  rw [ha.start hv,expand_one] at he
  exact ((tensor_aff ha n).unique hv hy ht).trans he.symm

theorem trapped (ha : Pencil A) (hv : Control v) {G : Set (QPoly I)}
    {σ : I → ℚ} {y : ℝ → Tensor n I} (hy : Motion (tensor A n) v y)
    (hc : ∀ t : ℝ, 0 ≤ t → Constraints G σ (y t)) :
    Kills (pulled (complexRows G) (Pencil.evolve A v)) (moment (y 0)) := by
  apply kills_pulled G σ (hc 0 le_rfl).1
  · exact fun _ ht => (ha.invertible hv ht).imp (fun _ h => h.1)
  intro t ht
  rw [← transition ha hv hy ht]
  exact hc _ ht

end SwitchingUES.Tensors
