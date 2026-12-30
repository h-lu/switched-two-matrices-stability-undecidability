module

public import SwitchingUES.Proof.Growth
public import Mathlib.Analysis.Convex.Integral

/-! One Euler step for an arbitrary measurable law. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

def drift (B : ℝ → Mat n ℝ) (t : ℝ) := 1 + ∫ r in (0:ℝ)..t, B r

def step (h : ℝ) (M : Mat n ℝ) := 1 + h • M

theorem drift_const (M : Mat n ℝ) (t : ℝ) : drift (fun _ => M) t = step t M := by
  rw [drift,step,intervalIntegral.integral_const,sub_zero]

theorem drift_hull (h : Hull A B) (ht : 0 < t) :
    ∃ M ∈ convexHull ℝ (range A), drift B t = step t M := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    ((hull_cap h).int ht.le)
  have he := (convex_convexHull ℝ (range A)).set_average_mem
    ((finite_range A).isClosed_convexHull ℝ)
    (show volume (Ioc 0 t) ≠ 0 by rw [Real.volume_Ioc,sub_zero]; exact ne_of_gt (ENNReal.ofReal_pos.mpr ht))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (h.2.filter_mono (ae_mono (Measure.restrict_mono_set _ (show Ioc 0 t ⊆ Ici 0 from fun _ h => h.1.le)))) hi
  refine ⟨_,he,?_⟩
  rw [drift,step,intervalIntegral.integral_of_le ht.le,average_eq,measureReal_def,
    Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht.le,
    smul_inv_smul₀ ht.ne']

theorem cap_hull (A : Family m n) {M : Mat n ℝ} (h : M ∈ convexHull ℝ (range A))
    (ha : ∀ i, ‖A i‖ ≤ K) : ‖M‖ ≤ K := by
  have s : range A ⊆ Metric.closedBall 0 K := by
    rintro _ ⟨i,rfl⟩
    simpa using ha i
  simpa using convexHull_min s (convex_closedBall _ _) h

theorem int_norm_const {f : ℝ → Mat n ℝ} {C : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ r ∂time, r ≤ t → ‖f r‖ ≤ C) : ‖∫ r in (0:ℝ)..t, f r‖ ≤ C*t := by
  have H : ∀ᵐ r ∂volume, r ∈ Ι 0 t → ‖f r‖ ≤ C := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_time.mp h] with r hr
    exact fun u => hr u.1.le u.2
  simpa only [sub_zero,abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae H

variable [NeZero n]

theorem step_bound {M : Mat n ℝ} (hm : ‖M‖ ≤ K) (ht : 0 ≤ t) :
    ‖step t M‖ ≤ exp (K*t) := by
  calc
    _ ≤ ‖(1 : Mat n ℝ)‖ + ‖t • M‖ := norm_add_le _ _
    _ ≤ K*t + 1 := by
      rw [norm_one,norm_smul,Real.norm_of_nonneg ht,add_comm,mul_comm t]
      gcongr
    _ ≤ _ := Real.add_one_le_exp _

theorem Coeff.close (hb : Coeff B K) (ht : 0 ≤ t) :
    ‖flow B t - 1‖ ≤ K * exp (K*t) * t := by
  rw [hb.equation ht,add_sub_cancel_left]
  apply int_norm_const ht
  filter_upwards [hb.bound,ae_time_ge] with x hx hx0
  intro hxt
  have hK := hb.nonneg
  exact (norm_mul_le _ _).trans (mul_le_mul hx
    ((hb.flow_norm hx0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hK)))
    (norm_nonneg _) hK)

theorem Coeff.euler (hb : Coeff B K) (ht : 0 ≤ t) :
    ‖flow B t - drift B t‖ ≤ (K*t)^2 * exp (K*t) := by
  rw [hb.equation ht,drift,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hb.int_mul ht (hb.flow_cont ht)) (hb.int ht)]
  have hK := hb.nonneg
  refine le_trans (int_norm_const (C := K*(K*exp (K*t)*t)) ht ?_) (by exact le_of_eq (by ring))
  filter_upwards [hb.bound,ae_time_ge] with x hx hx0
  intro hxt
  rw [← mul_sub_one]
  refine (norm_mul_le _ _).trans (mul_le_mul hx ((hb.close hx0).trans ?_) (norm_nonneg _) hK)
  gcongr

theorem one_step (h : Hull A B) (ha : ∀ i, ‖A i‖ ≤ K) (hk : 0 ≤ K) (ht : 0 < t) :
    ∃ M ∈ convexHull ℝ (range A), ‖flow B t - step t M‖ ≤ (K*t)^2 * exp (K*t) := by
  obtain ⟨M,hm,e⟩ := drift_hull h ht
  exact ⟨M,hm,e ▸ (hull_coeff h hk ha).euler ht.le⟩

end SwitchingUES
