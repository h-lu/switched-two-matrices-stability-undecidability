module

public import SwitchingUES.Proof.Coefficients
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! A convergent series of iterated matrix integrals for bounded measurable laws. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

/-- Terms of the Peano–Baker series, with later factors on the left. -/
def iterated (B : ℝ → Mat n ℝ) : ℕ → ℝ → Mat n ℝ
  | 0 => fun _ => 1
  | k+1 => fun t => ∫ r in (0 : ℝ)..t, B r * iterated B k r

/-- Evolution starting at zero. Only its values for nonnegative times will be used. -/
def flow (B : ℝ → Mat n ℝ) (t : ℝ) := ∑' k, iterated B k t

namespace Coeff

theorem iterated_cont (hb : Coeff B K) (ht : 0 ≤ t) (k : ℕ) :
    ContinuousOn (iterated B k) (Icc 0 t) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih => exact ac_on (hb.ac_mul ht ih) ht

private def major (K t : ℝ) (k : ℕ) := (K*t)^k / k.factorial

private theorem major_sum (K t : ℝ) : HasSum (major K t) (Real.exp (K*t)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private theorem step_major (hb : Coeff B K) {k : ℕ}
    (h : ∀ x : ℝ, 0 ≤ x → ‖iterated B k x‖ ≤ major K x k) (ht : 0 ≤ t) :
    (∫ x in (0 : ℝ)..t, ‖B x * iterated B k x‖) ≤ major K t (k+1) := by
  let c := K^(k+1) / (k.factorial : ℝ)
  calc
    _ ≤ ∫ x in (0 : ℝ)..t, c * x^k := by
      apply intervalIntegral.integral_mono_ae_restrict ht
        (hb.int_mul ht (hb.iterated_cont ht k)).norm
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [ae_time.mp hb.bound] with x hx
      intro hx'
      calc
        _ ≤ K * major K x k := (norm_mul_le _ _).trans
          (mul_le_mul (hx hx'.1) (h x hx'.1) (norm_nonneg _) hb.nonneg)
        _ = c * x^k := by rw [major,mul_pow]; unfold c; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero k),
        sub_zero,major,Nat.factorial_succ]
      unfold c
      push_cast
      rw [div_mul_div_comm,mul_comm _ (↑k+1:ℝ),← mul_pow]

variable [NeZero n]

private theorem iterated_bound (hb : Coeff B K) (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ‖iterated B k t‖ ≤ major K t k := by
  induction k with
  | zero => simp [iterated,major]
  | succ k ih =>
    intro t ht
    rw [iterated]
    exact (intervalIntegral.norm_integral_le_integral_norm ht).trans (hb.step_major ih ht)

theorem series (hb : Coeff B K) (ht : 0 ≤ t) :
    Summable fun k => iterated B k t :=
  (major_sum K t).summable.of_norm_bounded fun k => hb.iterated_bound k t ht

theorem flow_norm (hb : Coeff B K) (ht : 0 ≤ t) : ‖flow B t‖ ≤ Real.exp (K*t) :=
  (hb.series ht).hasSum.norm_le_of_bounded (major_sum K t) fun k => hb.iterated_bound k t ht

theorem flow_cont (hb : Coeff B K) (ht : 0 ≤ t) : ContinuousOn (flow B) (Icc 0 t) := by
  refine continuousOn_tsum (hb.iterated_cont ht) (major_sum K t).summable fun k x hx =>
    (hb.iterated_bound k x hx.1).trans ?_
  unfold major
  have hK := hb.nonneg
  have hx' := hx.1
  gcongr
  exact hx.2

theorem equation (hb : Coeff B K) (ht : 0 ≤ t) :
    flow B t = 1 + ∫ x in (0 : ℝ)..t, B x * flow B x := by
  let F (i : ℕ) (x : ℝ) := B x * iterated B i x
  have hF (i) : Integrable (F i) (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (hb.int_mul ht (hb.iterated_cont ht i))
  have hs : Summable fun i => ∫ x in Ioc 0 t, ‖F i x‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) ((summable_nat_add_iff 1).mpr (major_sum K t).summable)
    rw [← intervalIntegral.integral_of_le ht]
    exact hb.step_major (hb.iterated_bound i) ht
  have he := (hasSum_integral_of_summable_integral_norm hF hs).tsum_eq
  change (∑' k, iterated B k t) = _
  rw [(hb.series ht).tsum_eq_zero_add,iterated,intervalIntegral.integral_of_le ht]
  congr 1
  calc
    _ = ∑' i, ∫ x in Ioc 0 t, F i x := by
      apply tsum_congr
      intro i
      exact intervalIntegral.integral_of_le ht
    _ = _ := by
      rw [he]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact (hb.series hx.1.le).tsum_mul_left _

@[simp] theorem flow_zero (hb : Coeff B K) : flow B 0 = 1 := by
  simpa only [intervalIntegral.integral_same,add_zero] using hb.equation le_rfl

theorem flow_ac (hb : Coeff B K) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (flow B) 0 t := by
  apply ((const_ac 1 0 t).add (hb.ac_mul ht (hb.flow_cont ht))).congr
  rw [uIcc_of_le ht]
  exact fun _ hx => (hb.equation hx.1).symm

theorem flow_deriv (hb : Coeff B K) :
    ∀ᵐ t ∂time, HasDerivAt (flow B) (B t * flow B t) t := by
  have int : ∀ᵐ t ∂time, HasDerivAt
      (fun s => ∫ x in (0:ℝ)..s, B x * flow B x) (B t * flow B t) t := by
    apply ae_time_intervals
    intro k
    have hk : (0:ℝ) ≤ k := by positivity
    have hd := (hb.int_mul hk (hb.flow_cont hk)).ae_hasDerivAt_integral
    rw [uIcc_of_le hk] at hd
    filter_upwards [hd] with x hx
    exact fun h => hx h 0 ⟨le_rfl,hk⟩
  filter_upwards [int,ae_time_pos] with x hx hp
  exact (hx.const_add (1 : Mat n ℝ)).congr_of_eventuallyEq
    ((lt_mem_nhds hp).mono fun _ h => hb.equation (le_of_lt h))

end Coeff

end SwitchingUES
