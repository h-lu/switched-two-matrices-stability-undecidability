module

public import SwitchingUES.Proof.Period
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Concatenation of smooth complex coordinates with matching values at the half-turns. Local Lipschitz bounds suffice on each compact interval. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open scoped NNReal
variable {a b c t : ℝ} {m : ℕ}

theorem merge_lip {K : ℝ≥0} {f : Trace} (hab : a ≤ b) (hbc : b ≤ c)
    (h : LipschitzOnWith K f (Icc a b)) (g : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) := by
  have e (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc b c) :
      dist (f x) (f y) ≤ K * dist x y := by
    have u := (dist_triangle (f x) (f b) (f y)).trans
      (add_le_add (h.dist_le_mul x hx b (right_mem_Icc.mpr hab))
        (g.dist_le_mul b (left_mem_Icc.mpr hbc) y hy))
    rw [← mul_add,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr hy.1),show -(x-b) + -(b-y) = -(x-y) by ring] at u
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    exact u
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rcases le_total x b with l|l <;> rcases le_total y b with r|r
  · exact h.dist_le_mul _ ⟨hx.1,l⟩ _ ⟨hy.1,r⟩
  · exact e _ ⟨hx.1,l⟩ _ ⟨r,hy.2⟩
  · rw [dist_comm,dist_comm x y]; exact e _ ⟨hy.1,r⟩ _ ⟨l,hx.2⟩
  · exact g.dist_le_mul _ ⟨l,hx.2⟩ _ ⟨r,hy.2⟩

def boundary (i : ℕ) : ℝ := i * Real.pi

theorem boundary_succ (i : ℕ) : boundary (i+1) = boundary i + Real.pi := by
  unfold boundary; push_cast; ring

theorem boundary_nonneg (i : ℕ) : 0 ≤ boundary i := by unfold boundary; positivity

theorem segment_eq (h : t ∈ Ico (boundary m) (boundary (m+1))) : segment t = m := by
  rw [segment_iff ((boundary_nonneg m).trans h.1)]
  rw [mem_Ico,boundary_succ] at h
  change t-boundary m ∈ Ico _ _
  exact ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩

theorem segment_local (h : t ∈ Ioo (boundary m) (boundary (m+1))) :
    ∀ᶠ r in 𝓝 t, segment r = m :=
  by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with r he using segment_eq ⟨he.1.le,he.2⟩

theorem segment_ae : ∀ᵐ t ∂time, t ∈ Ioo (boundary (segment t)) (boundary (segment t+1)) := by
  have e : ∀ᵐ t ∂time, ∀ i, t ≠ boundary i := ae_all_iff.mpr fun i =>
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [e,ae_time_ge] with t ht hu
  have h : t-boundary (segment t) ∈ Ico 0 Real.pi := segment_mem hu
  rw [boundary_succ]
  exact ⟨lt_of_le_of_ne (sub_nonneg.mp h.1) (ht _).symm,by linarith [h.2]⟩

def stitch {Y : Type} (x : ℕ → ℝ → Y) (t : ℝ) := x (segment t) t

theorem stitch_meas {Y : Type} [MeasurableSpace Y] {x : ℕ → ℝ → Y}
    (h : ∀ i, Measurable (x i)) : Measurable (stitch x) := by
  have he : Measurable (fun p : ℝ × ℕ => x p.2 p.1) :=
    measurable_from_prod_countable_left h
  exact he.comp (measurable_id.prodMk (Nat.measurable_floor.comp (measurable_id.div_const _)))

theorem stitch_eq {x : ℕ → Trace}
    (h : ∀ i, x i (boundary (i+1)) = x (i+1) (boundary (i+1)))
    (ht : t ∈ Icc (boundary m) (boundary (m+1))) : stitch x t = x m t := by
  unfold stitch
  rcases ht.2.eq_or_lt with rfl|e
  · rw [segment_eq (m := m+1) ⟨le_rfl,by rw [boundary_succ (m+1)]; exact lt_add_of_pos_right _ Real.pi_pos⟩]
    exact (h _).symm
  · rw [segment_eq ⟨ht.1,e⟩]

theorem stitch_reg {x : ℕ → Trace} (hx : ∀ i, ContDiff ℝ 1 (x i))
    (h : ∀ i, x i (boundary (i+1)) = x (i+1) (boundary (i+1))) : CReg (stitch x) := by
  have e (i : ℕ) : ∃ K, LipschitzOnWith K (stitch x) (Icc 0 (boundary i)) := by
    induction i with
    | zero =>
      refine ⟨0,?_⟩
      simp only [boundary,Nat.cast_zero,zero_mul,Icc_self]
      exact lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb => by
        simp only [mem_singleton_iff] at ha hb; simp [ha,hb]
    | succ i ih =>
      obtain ⟨K,hk⟩ := ih
      obtain ⟨L,hl⟩ := (hx i).contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_Icc (boundary i) (boundary (i+1))) isCompact_Icc
      refine ⟨max K L,merge_lip (boundary_nonneg _) (by rw [boundary_succ]; linarith [Real.pi_pos])
        (hk.weaken (le_max_left _ _)) ?_⟩
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro u hu r hr
      rw [stitch_eq h hu,stitch_eq h hr]
      exact (hl.weaken (le_max_right K _)).dist_le_mul _ hu _ hr
  intro t ht
  obtain ⟨K,hk⟩ := e (segment t+1)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rw [uIcc_of_le ht]
  apply hk.mono
  apply Icc_subset_Icc le_rfl
  have u : t-boundary (segment t) < Real.pi := (segment_mem ht).2
  rw [boundary_succ]; linarith

end SwitchingUES.Waves
