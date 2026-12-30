module

public import SwitchingSupplement.Proof.Hull
public import SwitchingSupplement.Proof.Polytope

/-! Measurable replacement of a single mode by optimizing its simplex weight. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


variable {m l n : ℕ} {A : Family m n} {V : Family l n} {M D : Mat n ℝ}
  {B : ℝ → Mat n ℝ} {i : Fin m} {δ : ℝ}

def weights (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem compact_weights : IsCompact (weights m) := by
  have hc : IsClosed (weights m) :=
    (show IsClosed {w : Fin m → ℝ | ∀ i, 0 ≤ w i} by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset hc
  exact fun w hw => ⟨hw.1,fun i =>
    (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩

def average (A : Family m n) (w : Fin m → ℝ) := ∑ i, w i • A i

theorem average_cont : Continuous (average A) := by unfold average; fun_prop

def fiber (A : Family m n) (M : Mat n ℝ) := weights m ∩ {w | average A w = M}

theorem weight_exists (A : Family m n) (i : Fin m) (M : Mat n ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (M ∈ convexHull ℝ (range A) →
      ∃ w ∈ fiber A M, w i = r ∧ ∀ z ∈ fiber A M, z i ≤ r) ∧
      (M ∉ convexHull ℝ (range A) → r = 0) := by
  by_cases h : M ∈ convexHull ℝ (range A)
  · obtain ⟨u,hn,hs,e⟩ := (barycentric A M).mp h
    have hc : IsCompact (fiber A M) := compact_weights.inter_right
      (isClosed_eq average_cont continuous_const)
    obtain ⟨w,hw,he⟩ := hc.exists_isMaxOn ⟨u,⟨hn,hs⟩,e⟩ (continuous_apply i).continuousOn
    exact ⟨w i,hw.1.1 i,fun _ => ⟨w,hw,rfl,fun _ hz => he hz⟩,fun f => (f h).elim⟩
  exact ⟨0,le_rfl,fun f => (h f).elim,fun _ => rfl⟩

def weight (A : Family m n) (i : Fin m) (M : Mat n ℝ) := (weight_exists A i M).choose

theorem weight_spec (h : M ∈ convexHull ℝ (range A)) (i : Fin m) :
    ∃ w ∈ fiber A M, w i = weight A i M ∧ ∀ z ∈ fiber A M, z i ≤ weight A i M :=
  (weight_exists A i M).choose_spec.2.1 h

theorem measurable_weight (A : Family m n) (i : Fin m) : Measurable (weight A i) := by
  apply measurable_of_Ici
  intro r
  by_cases hr : r ≤ 0
  · have e : weight A i ⁻¹' Ici r = univ :=
      eq_univ_of_forall fun M => hr.trans (weight_exists A i M).choose_spec.1
    rw [e]; exact MeasurableSet.univ
  have e : weight A i ⁻¹' Ici r = average A '' (weights m ∩ {w | r ≤ w i}) := by
    ext M
    constructor
    · intro h
      have hm : M ∈ convexHull ℝ (range A) := by
        by_contra h'
        exact hr (le_trans h ((weight_exists A i M).choose_spec.2.2 h').le)
      obtain ⟨w,hw,he,_⟩ := weight_spec hm i
      exact ⟨w,⟨hw.1,le_trans h he.ge⟩,hw.2⟩
    rintro ⟨w,⟨hw,hrw⟩,rfl⟩
    have hm := (barycentric A (average A w)).mpr ⟨w,hw.1,hw.2,rfl⟩
    obtain ⟨_,_,_,he⟩ := weight_spec hm i
    exact le_trans hrw (he w ⟨hw,rfl⟩)
  rw [e]
  exact ((compact_weights.inter_right (isClosed_le continuous_const
    (continuous_apply i))).image average_cont).isClosed.measurableSet

def alter (A : Family m n) (i : Fin m) (D : Mat n ℝ) : Family m n :=
  fun j => A j + if j = i then D else 0

theorem alter_inside (h : Inside A V) (i : Fin m)
    (he : A i + D ∈ convexHull ℝ (range V)) : Inside (alter A i D) V := by
  intro j
  by_cases u : j = i
  · simpa [alter,u] using he
  simpa [alter,u] using h j

theorem alter_mem (h : M ∈ convexHull ℝ (range A)) (i : Fin m) (D : Mat n ℝ) :
    M + weight A i M • D ∈ convexHull ℝ (range (alter A i D)) := by
  obtain ⟨w,⟨hw,e⟩,he,_⟩ := weight_spec h i
  refine (barycentric _ _).mpr ⟨w,hw.1,hw.2,?_⟩
  change average A w = M at e
  simp only [alter,smul_add,Finset.sum_add_distrib]
  rw [← he,← e]
  simp [average,smul_ite]

def Relative (V : Family l n) (M D : Mat n ℝ) (δ : ℝ) : Prop :=
  M + D ∈ convexHull ℝ (range V) ∧ M + (-δ) • D ∈ convexHull ℝ (range V)

theorem alter_law (h : Inside A V) (hb : Hull A B) (hi : Relative V (A i) D δ)
    (hr : D.rank ≤ 1) :
    ∃ F : ℝ → Mat n ℝ, AEMeasurable F time ∧ Hull (alter A i D) (fun t => B t + F t) ∧
      ∀ᵐ t ∂time, (F t).rank ≤ 1 ∧ Relative V (B t) (F t) δ := by
  let F := fun t => weight A i (B t) • D
  have hf : AEMeasurable F time :=
    ((measurable_weight A i).comp_aemeasurable hb.1).smul aemeasurable_const
  have hu : Hull (alter A i D) (fun t => B t + F t) :=
    ⟨hb.1.add hf,hb.2.mono fun _ hm => alter_mem hm i D⟩
  have hv : Hull (alter A i ((-δ) • D)) (fun t => B t + (-δ) • F t) := by
    refine ⟨hb.1.add ((aemeasurable_const (b := -δ)).smul hf),?_⟩
    filter_upwards [hb.2] with t ht
    rw [show (-δ) • F t = weight A i (B t) • ((-δ) • D) from smul_comm _ _ _]
    exact alter_mem ht i _
  refine ⟨F,hf,hu,?_⟩
  filter_upwards [((alter_inside h i hi.1).hull hu).2,((alter_inside h i hi.2).hull hv).2]
    with t ht he
  refine ⟨?_,ht,he⟩
  simpa [F,smul_mul_assoc] using
    (Matrix.rank_mul_le_right (weight A i (B t) • (1 : Mat n ℝ)) D).trans hr

end SwitchingUES.Supplement.Rank
