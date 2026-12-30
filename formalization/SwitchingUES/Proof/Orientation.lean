module

public import SwitchingUES.Proof.Arc

/-! The nonnegative input fixes the orientation of each full arc. The last partial arc in the backward direction only needs the endpoint condition. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {E : EdgeSystem k} {a : ℝ} {c : Data k}

theorem Arc.local_force (hu : B.Arc E x a c) (hx : Flight B.U v x z)
    (ht : t ∈ Ioo (startAt a) (endAt a)) :
    ∀ᶠ r in near t, v r * (z r).re = B.rate (a+r) c := by
  have he : ∀ᶠ r in 𝓝 t, x r = B.position ((angle a).move r) (cx c) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [Phase.move_angle]
    exact hu.state r (inside.mp hr).1.le (Ioo_subset_Icc_self (inside.mp hr).2)
  filter_upwards [(B.signal (inside.mp ht).1 hx he).force] with r hr
  rw [← B.U.force_eval,← B.thrust_move,Phase.move_angle] at hr
  simp [rate,← hr]

theorem Arc.product (hu : B.Arc E x a c) (hx : Flight B.U v x z) (hv : Control v)
    (ha : a < Real.pi) (ht : t ∈ Icc (startAt a) (endAt a)) :
    0 ≤ B.rate (a+t) c * (z t).re := by
  let S := Ioo (startAt a) (endAt a)
  let f (r : ℝ) := B.rate (a+r) c * (z r).re
  have e (r) (hr : r ∈ S) : 0 ≤ f r := by
    have h₁ := (B.rate_cont a c).continuousAt.mul
      (Complex.continuous_re.continuousAt.comp (hx.pz.at_pos (inside.mp hr).1))
    apply ge_of_tendsto (f := f) (x := near r) (h₁.tendsto.mono_left inf_le_left)
    filter_upwards [hu.local_force hx hr,near_time (inside.mp hr).1 hv.2] with s hs hv
    unfold f
    rw [← hs,mul_assoc]
    exact mul_nonneg hv.1 (mul_self_nonneg _)
  have hn : (𝓝[S] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by unfold S; rwa [closure_Ioo (arc_lt ha).ne])
  have hc : ContinuousOn f (Icc (startAt a) (endAt a)) :=
    (B.rate_cont a c).continuousOn.mul (Complex.continuous_re.comp_continuousOn (c_reg_on hx.pz ha))
  exact ge_of_tendsto (x := 𝓝[S] t) ((hc _ ht).mono Ioo_subset_Icc_self).tendsto
    (eventually_mem_nhdsWithin.mono fun r hr => e r hr)

theorem Run.z_pos (h : B.Run E v a x z) (hs : B.Small) (hv : Control v)
    (hu : B.Arc E x a c) (ha : a < Real.pi) (ht : t ∈ Icc (startAt a) (endAt a)) :
    0 < (z t).re := by
  have ne (r) (hr : r ∈ Icc (startAt a) (endAt a)) : (z r).re ≠ 0 := by
    obtain ⟨hr,he⟩ := closed_arc.mp hr
    have hp := z_bound hs hu.valid.bound (a+r) (h.real _ hr).2
      (by rw [← hu.state r hr he,h.flight.fixed hr,h.norm])
    exact abs_pos.mp (by linarith)
  have ht' := right_mem_Icc.mpr (arc_lt ha).le
  have he := hu.product h.flight hv ha ht'
  rw [show a + endAt a = Real.pi by unfold endAt; ring] at he
  have hq := nonneg_of_mul_nonneg_right he (hs.end_pos hu.valid.bound)
  by_contra! hneg
  obtain ⟨r,hr,er⟩ := isPreconnected_Icc.intermediate_value ht ht'
    (Complex.continuous_re.comp_continuousOn (c_reg_on h.flight.pz ha))
    (show 0 ∈ Icc (z t).re (z (endAt a)).re from ⟨hneg,hq⟩)
  exact ne r hr er

theorem Run.orientation (h : B.Run E v a x z) (hs : B.Small) (hv : Control v)
    (hu : B.Arc E x a c) (ha : a ≤ 0) : c none = 1 := by
  have hp := ha.trans_lt Real.pi_pos
  have ht : Real.pi/2-a ∈ Icc (startAt a) (endAt a) := by
    rw [closed_arc,mem_Icc]; constructor
    · linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  have he := nonneg_of_mul_nonneg_left (hu.product h.flight hv hp ht) (h.z_pos hs hv hu hp ht)
  rw [show a + (Real.pi/2-a) = Real.pi/2 by ring] at he
  exact hu.valid.sign.resolve_right fun e => (hs.wrong hu.valid.bound e).not_ge he

end Setup
end SwitchingUES.Waves
