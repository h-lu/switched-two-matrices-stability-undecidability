module

public import SwitchingUES.Proof.SmoothArc

/-! Build a genuine measurable control and an absolutely continuous motion from the vertices of any infinite path. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {E : EdgeSystem k} {s : ℝ}

def sequenceP (B : Setup n k) (c : ℕ → Data k) :=
  stitch (fun i t => B.position (angle (offset 0 i + t)) (cx (c i)))
def sequenceZ (B : Setup n k) (c : ℕ → Data k) : Trace :=
  stitch (fun i t => (B.fuel (offset 0 i + t) (c i):ℂ))
def sequenceV (B : Setup n k) (c : ℕ → Data k) : Law :=
  stitch (fun i t => B.command (offset 0 i + t) (c i))

variable {c : ℕ → Data k}

theorem sequence_control (hs : B.Small) (hc : ∀ i, Bounded (c i)) (hp : ∀ i, c i none = 1) :
    Control (B.sequenceV c) := by
  constructor
  · apply Measurable.aemeasurable
    apply stitch_meas
    intro i
    exact (B.rate_cont _ _).measurable.div
      (measurable_const.sub (B.smooth_cost _ _).continuous.measurable).sqrt
  filter_upwards [ae_time_ge] with t ht
  have he := segment_of (a := 0) le_rfl ht
  rw [zero_add] at he
  exact Ioc_subset_Icc_self (hs.control (hc _) he.1 he.2.le (hp _))

theorem sequence_flight (hs : B.Small) (hc : ∀ i, Bounded (c i))
    (hl : ∀ i, group (c i) true = group (c (i+1)) false) :
    Flight B.U (B.sequenceV c) (B.sequenceP c) (B.sequenceZ c) := by
  have e (i) : B.position (angle (offset 0 i + boundary (i+1))) (cx (c i)) =
      B.position (angle (offset 0 (i+1) + boundary (i+1))) (cx (c (i+1))) := by
    rw [show offset 0 i + boundary (i+1) = Real.pi by rw [boundary_succ]; unfold boundary offset; ring,
      show offset 0 (i+1) + boundary (i+1) = 0 by unfold boundary offset; ring]
    exact (B.join _ _).mpr (hl i)
  constructor
  · intro j
    exact stitch_reg (x := fun i t => B.position (angle (offset 0 i+t)) (cx (c i)) j)
      (fun i => B.smooth_pos _ _ _) (fun i => congrFun (e i) j)
  · exact stitch_reg (x := fun i t => (B.fuel (offset 0 i+t) (c i):ℂ))
      (fun i => hs.smooth_fuel (hc i) _) (fun i => by simp only [fuel,cost,e i])
  · filter_upwards [segment_ae] with t ht
    intro i
    refine (hs.drive (hc (segment t)) (offset 0 (segment t)) t i).congr_of_eventuallyEq ?_
    filter_upwards [segment_local ht] with r hr
    simp only [sequenceP,stitch,hr]
  · filter_upwards [segment_ae] with t ht
    refine (hs.consume (hc (segment t)) (offset 0 (segment t)) t).congr_of_eventuallyEq ?_
    filter_upwards [segment_local ht] with r hr
    simp only [sequenceZ,stitch,hr]

theorem sequence_sample (B : Setup n k) (hc : ∀ i, Valid E (c i))
    (he : ∀ i, group (c i) false E.rho = s) (t : ℝ) :
    ∃ d, Valid E d ∧ group d false E.rho = s ∧
      B.sequenceP c t = B.position (angle (0+t)) (cx d) := by
  let i := segment t
  rcases offset_time 0 t i with e|e
  · exact ⟨c i,hc i,he i,by rw [← e]; rfl⟩
  · refine ⟨exchange (c i),(hc i).turn,(hc i).coord.symm.trans (he i),?_⟩
    change B.position (angle (offset 0 i+t)) (cx (c i)) = _
    rw [e,← B.exchange_pos (angle (0+t)) (exchange (c i)),exchange_twice]

theorem make (hs : B.Small) (h : E.Path s) :
    ∃ v, Control v ∧ ∃ x z, B.Record E v 0 x z s := by
  obtain ⟨f,hf,he⟩ := h
  let c (i : ℕ) := pack (f i) (f (i+1))
  have hc (i) : Valid E (c i) := Or.inl ⟨rfl,hf i⟩
  have hb (i) : Bounded (c i) := (hc i).bound
  have g := B.sequence_sample hc he
  have run : B.Run E (B.sequenceV c) 0 (B.sequenceP c) (B.sequenceZ c) := by
    refine ⟨sequence_flight hs hb (fun _ => rfl),hs.energy (hb _) _,?_,?_⟩
    · exact fun t _ => ⟨B.position_real _ _,by simp [sequenceZ,stitch]⟩
    · intro t _ _
      obtain ⟨d,hd,_,e⟩ := g t
      exact ⟨d,hd,e⟩
  exact ⟨_,sequence_control hs hb (fun _ => rfl),_,_,run,⟨le_rfl,Real.pi_pos⟩,fun t _ => g t⟩

end Setup
end SwitchingUES.Waves
