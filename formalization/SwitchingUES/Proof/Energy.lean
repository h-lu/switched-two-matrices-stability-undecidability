module

public import SwitchingUES.Proof.Witness
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Energy identity and the exact zero-dissipation criterion. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

variable {x : ℝ → State n}

theorem Solves.ac (h : Solves B x) (hs : 0 ≤ s) (ht : s ≤ t) :
    AbsolutelyContinuousOnInterval x s t :=
  (h.1 t (hs.trans ht)).mono (by
    rw [uIcc_of_le ht,uIcc_of_le (hs.trans ht)]; exact Icc_subset_Icc hs le_rfl)

theorem everywhere {E : Type} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ∀ T : ℝ, 0 < T → ContinuousOn f (Icc 0 T))
    (hg : ∀ T : ℝ, 0 < T → ContinuousOn g (Icc 0 T))
    (e : f =ᵐ[time] g) (ht : 0 ≤ t) : f t = g t := by
  have hp : 0 < t+1 := by linarith
  exact Measure.eqOn_Icc_of_ae_eq volume hp.ne
    (e.filter_mono (ae_mono (Measure.restrict_mono_set _ Icc_subset_Ici_self)))
    (hf _ hp) (hg _ hp) ⟨ht,by linarith⟩

namespace Quad

variable {g : Quad n} {loss : State n → ℝ}

/-- Pointwise algebra to verify on the two vertices. -/
structure Dissipates (g : Quad n) (A : Family m n) (loss : State n → ℝ) : Prop where
  cont : Continuous loss
  nn : ∀ v, 0 ≤ loss v
  identity : ∀ i v, g.dot v ((A i).mulVec v) = -loss v

theorem dot_linear (g : Quad n) (u x y : State n) (a b : ℝ) :
    g.dot u (a • x + b • y) = a * g.dot u x + b * g.dot u y := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Dissipates.at_hull (h : g.Dissipates A loss) {M : Mat n ℝ}
    (hM : M ∈ convexHull ℝ (range A)) (v) : g.dot v (M.mulVec v) = -loss v := by
  let S := {X : Mat n ℝ | g.dot v (X.mulVec v) = -loss v}
  have hS : Convex ℝ S := by
    intro X hx Y hy a b _ _ e
    change g.dot v (X.mulVec v) = _ at hx
    change g.dot v (Y.mulVec v) = _ at hy
    change g.dot v _ = _
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,g.dot_linear,
      hx,hy,← add_mul,e,one_mul]
  refine convexHull_min ?_ hS hM
  rintro _ ⟨i,rfl⟩
  exact h.identity i v

theorem energy_ac (g : Quad n) (h : AbsolutelyContinuousOnInterval x s t) :
    AbsolutelyContinuousOnInterval (fun r => g.energy (x r)) s t := by
  apply sum_ac Finset.univ (f := fun i r => g.w i * (x r i)^2)
  intro i _
  simp only [sq]
  exact ((index_ac h i).mul (index_ac h i)).const_mul _

theorem energy_derivative (g : Quad n) {v : State n} (h : HasDerivAt x v t) :
    HasDerivAt (fun r => g.energy (x r)) (2 * g.dot (x t) v) t := by
  rw [dot,Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun i r => g.w i * (x r i)^2)
  intro i _
  convert ((index_derivative h i).fun_pow 2).const_mul (g.w i) using 1
  norm_num
  ring

namespace Dissipates

theorem derivative (h : g.Dissipates A loss) (hb : Hull A B) (hx : Solves B x) :
    ∀ᵐ t ∂time, HasDerivAt (fun r => g.energy (x r)) (2 * -loss (x t)) t := by
  filter_upwards [hb.2,hx.2] with t ht hd
  rw [← h.at_hull ht]
  exact g.energy_derivative hd

theorem contractive (h : g.Dissipates A loss) : g.Contractive A := by
  intro B hb x hx s hs t _ hst
  apply Real.sqrt_le_sqrt
  have ac := g.energy_ac (hx.ac hs hst)
  apply sub_nonpos.mp
  rw [← ac.integral_deriv_eq_sub]
  have he : (∫ r in s..t, deriv (fun u => g.energy (x u)) r) ≤
      ∫ _r in s..t, (0:ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hst ac.intervalIntegrable_deriv
      intervalIntegrable_const
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ae_time.mp (h.derivative hb hx)] with r hr
    intro h'
    rw [(hr (le_trans hs h'.1)).deriv]
    linarith [h.nn (x r)]
  simpa using he

theorem zero_of_constant (h : g.Dissipates A loss) (hb : Hull A B) (hx : Solves B x)
    (hc : ∀ t, 0 ≤ t → g.len (x t) = 1) (ht : 0 ≤ t) : loss (x t) = 0 := by
  have h0 : (fun t => loss (x t)) =ᵐ[time] fun _ => 0 := by
    filter_upwards [h.derivative hb hx,ae_time_pos] with r hr hp
    have c : HasDerivAt (fun t => g.energy (x t)) 0 r := by
      apply (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with u hu
      rw [← g.sq_len,hc _ hu.le,one_pow]
    have e := hr.unique c
    change loss _ = _
    linarith
  exact everywhere (fun T hT => h.cont.comp_continuousOn (ac_on (hx.1 _ hT.le) hT.le))
    (fun _ _ => continuousOn_const) h0 ht

theorem lossless_iff (h : g.Dissipates A loss) (hb : Hull A B) :
    g.Lossless B ↔ ∃ x, Solves B x ∧ x 0 ≠ 0 ∧ ∀ t, 0 ≤ t → loss (x t) = 0 := by
  constructor
  · rintro ⟨x,hx,hc⟩
    refine ⟨x,hx,fun z => ?_,fun t ht => h.zero_of_constant hb hx hc ht⟩
    have e := hc 0 le_rfl
    rw [z,g.zero] at e
    exact zero_ne_one e
  rintro ⟨x,hx,h0,hz⟩
  have he (t : ℝ) (ht : 0 ≤ t) : g.len (x t) = g.len (x 0) := by
    have d := g.energy_ac (hx.1 _ ht)
    obtain ⟨c,hc⟩ := d.const_of_ae_hasDerivAt_zero (by
      rw [uIcc_of_le ht]
      filter_upwards [ae_time.mp (h.derivative hb hx)] with r hr
      intro h'
      simpa only [hz _ h'.1,neg_zero,mul_zero] using hr h'.1)
    exact congrArg Real.sqrt ((hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm)
  let c := (g.len (x 0))⁻¹
  have hp : 0 < g.len (x 0) := g.positive h0
  refine ⟨fun t => c • x t,⟨fun T hT => (hx.1 T hT).const_smul c,?_⟩,fun t ht => ?_⟩
  · filter_upwards [hx.2] with t ht
    rw [Matrix.mulVec_smul]
    exact ht.const_smul c
  · rw [g.smul,he _ ht,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

end Dissipates
end Quad
end SwitchingUES
