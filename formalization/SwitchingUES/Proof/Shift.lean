module

public import SwitchingUES.Proof.Adjoint

/-! Translation, concatenation and equality modulo null sets. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

def shift {Y : Type} (B : ℝ → Y) (s t : ℝ) := B (t+s)

def splice {Y : Type} (B D : ℝ → Y) (s t : ℝ) := if t < s then B t else D (t-s)

theorem shift_qmp (hs : 0 ≤ s) :
    QuasiMeasurePreserving (fun x => x + s) time time :=
  ((measurePreserving_add_right volume s).restrict_preimage
    (measurableSet_Ici (a := 0))).quasiMeasurePreserving.mono_left
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _
        (fun _ hx => add_nonneg hx hs)))

theorem shift_listed (h : Listed A B) (hs : 0 ≤ s) : Listed A (shift B s) := by
  obtain ⟨σ,hσ,e⟩ := h
  exact ⟨shift σ s,hσ.comp_quasiMeasurePreserving (shift_qmp hs),(shift_qmp hs).ae e⟩

theorem shift_hull (h : Hull A B) (hs : 0 ≤ s) : Hull A (shift B s) :=
  ⟨h.1.comp_quasiMeasurePreserving (shift_qmp hs),(shift_qmp hs).ae h.2⟩

theorem measurable_selection (h : Listed A B) :
    ∃ σ : ℝ → Fin m, Measurable σ ∧ B =ᵐ[time] A ∘ σ := by
  obtain ⟨σ,hσ,e⟩ := h
  exact ⟨_,hσ.measurable_mk,e.trans (hσ.ae_eq_mk.fun_comp A)⟩

theorem splice_listed (h : Listed A B) (d : Listed A D) (s : ℝ) :
    Listed A (splice B D s) := by
  obtain ⟨σ,hσ,e⟩ := measurable_selection h
  obtain ⟨τ,hτ,r⟩ := measurable_selection d
  refine ⟨splice σ τ s,(Measurable.ite measurableSet_Iio hσ
    (hτ.comp (measurable_id.sub_const s))).aemeasurable,?_⟩
  apply ae_time.mpr
  filter_upwards [ae_time.mp e,
    (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae (ae_time.mp r)]
      with t ht hd
  intro ht0
  by_cases u : t < s
  · simpa [splice,u] using ht ht0
  simpa [splice,u] using hd (sub_nonneg.mpr (le_of_not_gt u))

theorem shift_splice (B D : ℝ → Mat n ℝ) (s : ℝ) :
    shift (splice B D s) s =ᵐ[time] D := by
  filter_upwards [ae_time_ge] with t ht
  simp [shift,splice,not_lt.mpr (le_add_of_nonneg_left ht)]

theorem shift_shift {Y : Type} (f : ℝ → Y) (s t : ℝ) :
    shift (shift f s) t = shift f (s+t) := by
  funext r
  simp only [shift,add_assoc,add_comm t s]

namespace Coeff

theorem translated (hb : Coeff B K) (hs : 0 ≤ s) : Coeff (shift B s) K :=
  ⟨hb.nonneg,hb.meas.comp_quasiMeasurePreserving (shift_qmp hs),(shift_qmp hs).ae hb.bound⟩

variable [NeZero n]

theorem interval_eq {C : ℝ} (hb : Coeff B K) (hd : Coeff D C)
    (ht : 0 ≤ t) (e : B =ᵐ[volume.restrict (Ico 0 t)] D) : flow B t = flow D t := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨hx,dx⟩ := hb.solves (Pi.single j 1)
  have he : ∀ᵐ x ∂volume, x ∈ Icc 0 t → B x = D x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp e,
      show ∀ᵐ x ∂volume, x ≠ t from by simp [ae_iff] ] with x h hxt
    exact fun h' => h ⟨h'.1,h'.2.lt_of_ne hxt⟩
  have u := hd.unique ht (hx t ht) (by
    filter_upwards [ae_time.mp dx,he] with x h h'
    intro hxt
    rw [← h' hxt]
    exact h hxt.1)
  simpa only [hb.flow_zero,Matrix.one_mulVec] using u

theorem ae_eq {C : ℝ} (hb : Coeff B K) (hd : Coeff D C)
    (ht : 0 ≤ t) (e : B =ᵐ[time] D) : flow B t = flow D t :=
  hb.interval_eq hd ht (e.filter_mono (ae_mono (Measure.restrict_mono_set _ Ico_subset_Ici_self)))

theorem diff (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow B t - flow B s = ∫ r in s..t, B r * flow B r := by
  rw [hb.equation ht,hb.equation hs,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hb.int_mul ht (hb.flow_cont ht))
      (hb.int_mul hs (hb.flow_cont hs))]

theorem offset_ac (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (shift (flow B) s) 0 t := by
  have hc : ContinuousOn (shift (flow B) s) (Icc 0 t) :=
    (hb.flow_cont (add_nonneg ht hs)).comp (continuous_id.add_const s).continuousOn
      fun _ h => ⟨add_nonneg h.1 hs,add_le_add_left h.2 _⟩
  apply ((const_ac (flow B s) 0 t).add ((hb.translated hs).ac_mul ht hc)).congr
  rw [uIcc_of_le ht]
  intro u hu
  change flow B s + (∫ r in (0:ℝ)..u, B (r+s) * flow B (r+s)) = flow B (u+s)
  rw [intervalIntegral.integral_comp_add_right (fun r => B r * flow B r) s,
    zero_add,← hb.diff hs (add_nonneg hu.1 hs),add_sub_cancel]

theorem cocycle (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow B (s+t) = flow (shift B s) t * flow B s := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have u := (hb.translated hs).unique ht (mv_ac (Pi.single j 1) (hb.offset_ac hs ht))
    (by
      filter_upwards [ae_time.mp ((shift_qmp hs).ae hb.flow_deriv)] with r dr
      intro hr
      rw [Matrix.mulVec_mulVec]
      exact mv_derivative _ ((dr hr.1).comp_add_const r s))
  simpa only [shift, zero_add, Matrix.mulVec_mulVec,add_comm t s] using u

end Coeff

variable [NeZero n]

theorem flow_splice (h : Listed A B) (d : Listed A D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (splice B D s) (s+t) = flow D t * flow B s := by
  have hp := listed_cap (splice_listed h d s)
  have l : splice B D s =ᵐ[volume.restrict (Ico 0 s)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using ite_eq_left hx.2
  rw [hp.cocycle hs ht,hp.interval_eq (listed_cap h) hs l,
    (hp.translated hs).ae_eq (listed_cap d) ht (shift_splice B D s)]

end SwitchingUES
