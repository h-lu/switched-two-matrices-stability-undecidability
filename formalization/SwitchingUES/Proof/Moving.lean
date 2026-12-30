module

public import SwitchingUES.Proof.TwoPoints

/-! A neighborhood of the next contact certifies that neither input channel is identically inactive almost everywhere. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {E : EdgeSystem k} {a s : ℝ}

theorem Record.active (h : B.Record E v a x z s) (hs : B.Small) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ r in near t,
      v r * (z r).re ≠ 0 ∧ v r * B.U.wheel (a+r) false ≠ 0 := by
  obtain ⟨c,hc⟩ := h.toRun.arc h.phase.2
  let S := Ioo (startAt a) (endAt a)
  have hn : (𝓝[S] (endAt a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      unfold S; rw [closure_Ioo (arc_lt h.phase.2).ne]
      exact right_mem_Icc.mpr (arc_lt h.phase.2).le)
  have he : ∀ᶠ r in 𝓝 (endAt a), B.rate (a+r) c ≠ 0 ∧ B.U.wheel (a+r) false ≠ 0 := by
    have e : a + endAt a = Real.pi := by unfold endAt; ring
    exact ((B.rate_cont a c).continuousAt.eventually_ne
      (by rw [e]; exact (hs.end_pos hc.valid.bound).ne')).and
      ((B.U.wheel_cont a).continuousAt.eventually_ne (by rw [e,Bank.at_pi]; exact one_ne_zero))
  obtain ⟨t,ht,hr,hq⟩ := (eventually_mem_nhdsWithin.and
    (he.filter_mono (nhdsWithin_le_nhds (s := S)))).exists
  refine ⟨t,(inside.mp ht).1,?_⟩
  filter_upwards [hc.local_force h.flight ht,
    localize ((B.rate_cont a c).continuousAt.eventually_ne hr),
    localize ((B.U.wheel_cont a).continuousAt.eventually_ne hq)] with r er hu hw
  have hv : v r * (z r).re ≠ 0 := er.trans_ne hu
  exact ⟨hv,mul_ne_zero (left_ne_zero_of_mul hv) hw⟩

theorem Record.shows (h : B.Record E v a x z s) (hs : B.Small)
    {r : Selector n k} (hr : B.detects r) :
    Shows B.U.chain v s (fun t => B.screen E r (x t) (z t) (a+t)) := by
  have hx := (h.flight.duo 1).real.der
  obtain ⟨t,ht,he⟩ := h.active hs
  refine ⟨?_,?_,?_,?_,?_,fun _ hu => h.readout _ hu,h.detect hr,?_,?_⟩
  · simp only [screenP,screenZ]
    filter_upwards [hx] with t h using fun i => h (cell i)
  · simp only [screenP,screenZ]
    filter_upwards [hx] with t h using h zcell
  · simp only [screenE]
    exact Eventually.of_forall (B.U.spoke_der a)
  · simp only [screenR]
    exact Eventually.of_forall (B.U.wheel_der a)
  · simp only [screenE]
    exact Eventually.of_forall fun t => (B.U.see _).trans (congrFun (B.screenR _ _ _ _ _).symm _)
  · intro e
    obtain ⟨u,⟨hn,_⟩,hu⟩ := (he.and (near_time ht e)).exists
    rw [B.screenZ] at hu
    exact hn hu
  · intro e
    obtain ⟨u,⟨_,hn⟩,hu⟩ := (he.and (near_time ht e)).exists
    apply hn
    rw [← B.screenR E r (x u) (z u)]
    exact hu

end Setup
end SwitchingUES.Waves
