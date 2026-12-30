module

public import SwitchingUES.Proof.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Integrals of almost everywhere bounded coefficients on the nonnegative half-line. -/
@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

theorem listedHull (h : Listed A B) : Hull A B := by
  obtain ⟨σ,hσ,he⟩ := h
  refine ⟨((measurable_of_finite A).comp_aemeasurable hσ).congr he.symm, ?_⟩
  filter_upwards [he] with t ht
  exact subset_convexHull ℝ _ ⟨σ t,ht.symm⟩

theorem listed_const (A : Family m n) (i : Fin m) : Listed A (fun _ => A i) :=
  ⟨fun _ => i,aemeasurable_const,EventuallyEq.rfl⟩

theorem ae_time {p : ℝ → Prop} :
    (∀ᵐ t ∂time, p t) ↔ ∀ᵐ t ∂volume, 0 ≤ t → p t :=
  ae_restrict_iff' measurableSet_Ici

theorem ae_time_ge : ∀ᵐ t ∂time, 0 ≤ t :=
  ae_restrict_mem measurableSet_Ici

theorem ae_time_pos : ∀ᵐ t ∂time, 0 < t := by
  have h : ∀ᵐ t ∂time, t ≠ 0 := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ae_time_ge,h] with t ht hn using ht.lt_of_ne (Ne.symm hn)

theorem ae_time_intervals {p : ℝ → Prop}
    (h : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) k → p t) :
    ∀ᵐ t ∂time, p t := by
  apply ae_time.mpr
  filter_upwards [ae_all_iff.mpr h] with t ht
  obtain ⟨k,hk⟩ := exists_nat_gt t
  exact fun ht0 => ht k ⟨ht0,hk.le⟩

theorem ae_length {p : ℝ → Prop} (h : ∀ᵐ u ∂time, p u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᵐ u ∂volume, u ∈ Ι s t → p u := by
  filter_upwards [ae_time.mp h] with u hu
  exact fun hst => hu ((le_min hs ht).trans hst.1.le)

/-- The bound only holds almost everywhere. No representative is fixed. -/
structure Coeff (B : ℝ → Mat n ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  meas : AEMeasurable B time
  bound : ∀ᵐ t ∂time, ‖B t‖ ≤ K

def cap (A : Family m n) : ℝ := ∑ i, ‖A i‖

theorem cap_nonneg (A : Family m n) : 0 ≤ cap A := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem le_cap (A : Family m n) (i : Fin m) : ‖A i‖ ≤ cap A :=
  Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)

theorem hull_coeff (h : Hull A B) (hK : 0 ≤ K) (ha : ∀ i, ‖A i‖ ≤ K) : Coeff B K := by
  have hsub : range A ⊆ Metric.closedBall 0 K := by
    rintro _ ⟨i,rfl⟩
    simpa using ha i
  refine ⟨hK,h.1,?_⟩
  filter_upwards [h.2] with t ht
  simpa using convexHull_min hsub (convex_closedBall _ _) ht

theorem hull_cap (h : Hull A B) : Coeff B (cap A) :=
  hull_coeff h (cap_nonneg A) (le_cap A)

theorem listed_cap (h : Listed A B) : Coeff B (cap A) := hull_cap (listedHull h)

variable {E : Type} [NormedAddCommGroup E] {f : ℝ → E}

theorem int_of_bound (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ r ∂volume, r ∈ Icc 0 T → ‖f r‖ ≤ K)
    (ht : t ∈ Icc 0 T) : IntervalIntegrable f volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
  have HI : IntegrableOn f (Icc 0 T) := by
    have hc : IntegrableOn (fun _ : ℝ => K) (Icc 0 T) :=
      continuousOn_const.integrableOn_Icc
    exact Integrable.mono' hc hf ((ae_restrict_iff' measurableSet_Icc).mpr hb)
  exact HI.mono_set (Icc_subset_Icc le_rfl ht.2)

theorem primitive_ac [NormedSpace ℝ E] (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ r ∂volume, r ∈ Icc 0 T → ‖f r‖ ≤ K) :
    AbsolutelyContinuousOnInterval (fun t => ∫ u in (0 : ℝ)..t, f u) 0 T := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K,hK⟩)
  rw [uIcc_of_le hT]
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  rw [intervalIntegral.integral_interval_sub_left (int_of_bound hf hb hx) (int_of_bound hf hb hy),
    Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hb] with u hu
  exact fun h => hu ⟨(le_min hy.1 hx.1).trans h.1.le,h.2.trans (max_le hy.2 hx.2)⟩

theorem Coeff.int (hb : Coeff B K) (ht : 0 ≤ t) : IntervalIntegrable B volume 0 t :=
  int_of_bound (hb.meas.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono_set _ (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)))
    ((ae_time.mp hb.bound).mono fun _ h hr => h hr.1) ⟨ht,le_rfl⟩

theorem Coeff.meas_mul (hb : Coeff B K) (hx : ContinuousOn Φ (Icc 0 T)) :
    AEStronglyMeasurable (fun r => B r * Φ r) (volume.restrict (Icc 0 T)) :=
  (hb.meas.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono_set _ Icc_subset_Ici_self)).mul
    (hx.aestronglyMeasurable measurableSet_Icc)

theorem Coeff.bound_mul (hb : Coeff B K) (hx : ContinuousOn Φ (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ r ∂volume, r ∈ Icc 0 T → ‖B r * Φ r‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  refine ⟨K * |C|,mul_nonneg hb.nonneg (abs_nonneg _),?_⟩
  filter_upwards [ae_time.mp hb.bound] with r hr
  intro h
  exact (norm_mul_le _ _).trans (mul_le_mul (hr h.1) ((hC r h).trans (le_abs_self C))
    (norm_nonneg _) hb.nonneg)

theorem Coeff.int_mul (hb : Coeff B K) (ht : 0 ≤ t) (hx : ContinuousOn Φ (Icc 0 t)) :
    IntervalIntegrable (fun r => B r * Φ r) volume 0 t := by
  obtain ⟨_,_,h⟩ := hb.bound_mul hx
  exact int_of_bound (hb.meas_mul hx) h ⟨ht,le_rfl⟩

theorem Coeff.ac_mul (hb : Coeff B K) (hT : 0 ≤ T) (hx : ContinuousOn Φ (Icc 0 T)) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in (0 : ℝ)..t, B r * Φ r) 0 T := by
  obtain ⟨_,hc,h⟩ := hb.bound_mul hx
  exact primitive_ac hT hc (hb.meas_mul hx) h

theorem const_ac (e : E) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ => e) a b :=
  (LipschitzWith.const e).lipschitzOnWith.absolutelyContinuousOnInterval

theorem ac_on {a b : ℝ} (h : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b) :
    ContinuousOn f (Icc a b) := by simpa only [uIcc_of_le hab] using h.continuousOn

end SwitchingUES
