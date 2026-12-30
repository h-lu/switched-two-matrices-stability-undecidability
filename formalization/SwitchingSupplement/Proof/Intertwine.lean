module

public import SwitchingSupplement.Proof.PositiveFlow

/-! Intertwining of arbitrary measurable transitions and two-sided bounds in the actual Euclidean operator norm. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Dynamics Pencils
variable {n l : ℕ} {k : Fin n} {G : Family 2 l} {A : Family 2 n}
  {P : Rect n l ℝ} {R : Rect l n ℝ} {B : ℝ → Mat l ℝ} {D : ℝ → Mat n ℝ} {t : ℝ}

theorem solve_map (h : ∀ᵐ u ∂time, P * B u = D u * P)
    {x : ℝ → State l} (a : Solves B x) : Solves D (fun u => P.mulVec (x u)) := by
  let f : State l →L[ℝ] State n := P.mulVecLin.toContinuousLinearMap
  refine ⟨fun T hT => f.lipschitzWith.comp_absolutelyContinuousOnInterval (a.1 T hT),?_⟩
  filter_upwards [a.2,h] with u hu eq
  rw [Matrix.mulVec_mulVec,← eq,← Matrix.mulVec_mulVec]
  exact f.hasFDerivAt.comp_hasDerivAt u hu

theorem link [NeZero n] [NeZero l] (b : Hull G B) (d : Hull A D)
    (h : ∀ᵐ u ∂time, P * B u = D u * P) (ht : 0 ≤ t) :
    P * flow B t = flow D t * P := by
  apply Matrix.mulVec_injective
  funext x
  have r := (hull_cap d).transition.2.2 _ (solve_map h ((hull_cap b).solves x)) _ ht
  rw [(hull_cap b).flow_zero,Matrix.one_mulVec] at r
  rwa [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

def factor (P : Rect n l ℝ) := 1 + ∑ j, ∑ i, |P i j|

theorem factor_pos : 0 < factor P :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem lift_bound {U : Mat l ℝ} {V : Mat n ℝ} (row : ∀ j, P k j = 1)
    (a : ∀ i j, 0 ≤ U i j) (e : P * U = V * P) : ‖U‖ ≤ factor P * ‖V‖ := by
  have s (j : Fin l) : ∑ i, |U i j| ≤ (∑ i, |P i j|) * ‖V‖ := by
    have eq : ∑ i, |U i j| = (P * U) k j := by
      simp only [Matrix.mul_apply,row,one_mul,fun i => abs_of_nonneg (a i j)]
    rw [eq,e,Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (entry_le _ _ _) (abs_nonneg _)
  apply (norm_le_size U).trans
  rw [size,Finset.sum_comm,factor,add_mul,one_mul,Finset.sum_mul]
  exact le_add_of_nonneg_of_le (norm_nonneg _) (Finset.sum_le_sum fun i _ => s i)

theorem reverse_bound {U : Mat l ℝ} {V : Mat n ℝ} (a : P * R = 1) (e : P * U = V * P) :
    ‖V‖ ≤ (1 + ‖P‖ * ‖R‖) * ‖U‖ := by
  have r : P * U * R = V := by rw [e,Matrix.mul_assoc,a,Matrix.mul_one]
  calc
    _ = ‖P * U * R‖ := congrArg _ r.symm
    _ ≤ ‖P‖ * ‖U‖ * ‖R‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ _ := by rw [mul_right_comm,add_mul]; exact le_add_of_nonneg_left (by positivity)

theorem project_mix (a : ∀ j, P * G j = A j * P) (r : ℝ) :
    P * mix G r = mix A r * P := by
  simp only [mix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,a]

theorem select_hull (a : ∀ j, P * G j = A j * P) (b : Hull G B) :
    ∃ D, Hull A D ∧ (∀ᵐ u ∂time, P * B u = D u * P) ∧ (Periodic B → Periodic D) := by
  obtain ⟨v,hv,z,c⟩ := selector b
  refine ⟨_,hull A hv,?_,fun p => ?_⟩
  · exact z.mono fun _ e => by rw [e]; exact project_mix a _
  obtain ⟨r,hr,u⟩ := c p
  exact ⟨r,hr,u.mono fun _ w => congrArg (mix A) w⟩

variable [NeZero n] [NeZero l]

theorem transfer_bound (row : ∀ j, P k j = 1) (w : StrictMetzler G) (b : Hull G B)
    (d : Hull A D) (h : ∀ᵐ u ∂time, P * B u = D u * P) (ht : 0 ≤ t) :
    ‖flow B t‖ ≤ factor P * ‖flow D t‖ :=
  lift_bound row (flow_nonnegative w b ht) (link b d h ht)

theorem transfer_decay (row : ∀ j, P k j = 1) (w : StrictMetzler G) (b : Hull G B)
    (d : Hull A D) (h : ∀ᵐ u ∂time, P * B u = D u * P)
    {C η : ℝ} (z : Decay D C η) : Decay B (factor P * C) η := by
  obtain ⟨Φ,g,s⟩ := z
  refine ⟨_,(hull_cap b).transition,fun t ht => ?_⟩
  have r := s t ht
  rw [(hull_cap d).flow_eq g ht] at r
  rw [mul_assoc]
  exact (transfer_bound row w b d h ht).trans (mul_le_mul_of_nonneg_left r factor_pos.le)

theorem ues (row : ∀ j, P k j = 1) (w : StrictMetzler G) (r : P * R = 1)
    (a : ∀ j, P * G j = A j * P) : UES G ↔ UES A := by
  constructor
  · rintro ⟨C,η,hC,hη,z⟩
    refine ⟨(1+‖P‖*‖R‖)*C,η,by positivity,hη,?_⟩
    rintro D ⟨σ,hσ,e⟩
    have b : Listed G (G ∘ σ) := ⟨_,hσ,EventuallyEq.rfl⟩
    have d : Listed A D := ⟨_,hσ,e⟩
    obtain ⟨Φ,g,s⟩ := z _ b
    refine ⟨_,(listed_cap d).transition,fun t ht => ?_⟩
    have p : ∀ᵐ u ∂time, P * (G ∘ σ) u = D u * P :=
      e.mono fun _ h => by rw [h]; exact a _
    have q := s t ht
    rw [(listed_cap b).flow_eq g ht] at q
    rw [mul_assoc]
    exact (reverse_bound r (link (listedHull b) (listedHull d) p ht)).trans
      (mul_le_mul_of_nonneg_left q (by positivity))
  rintro ⟨C,η,hC,hη,z⟩
  refine ⟨factor P*C,η,mul_pos factor_pos hC,hη,?_⟩
  rintro B ⟨σ,hσ,e⟩
  have b : Listed G B := ⟨_,hσ,e⟩
  have d : Listed A (A ∘ σ) := ⟨_,hσ,EventuallyEq.rfl⟩
  exact transfer_decay row w (listedHull b) (listedHull d)
    (e.mono fun _ h => by rw [h]; exact a _) (z _ d)

end SwitchingUES.Supplement.Positive
