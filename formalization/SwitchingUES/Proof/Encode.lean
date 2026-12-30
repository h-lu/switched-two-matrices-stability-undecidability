module

public import SwitchingUES.Proof.Moving

/-! The rational skew pencil, polynomial tests and observations give an exact script for the directed path predicate. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {E : EdgeSystem k} {a s : ℝ} {r : Selector n k}

theorem Record.plays (h : B.Record E v a x z s) (hs : B.Small) (hr : B.detects r) :
    (B.script E r).plays v s := by
  refine ⟨fun t => reVec (showAt (x t) (z t) (angle (a+t))),
    fun t => reVec (showAt (x t) (z t) (-angle (a+t))),?_,?_,?_,?_,
    fun _ _ => flip_re _ _ _,fun t ht => (h.points ht).1,fun t ht => (h.points ht).2,h.shows hs hr⟩
  · simpa only [Phase.move_angle,showAt,script] using (h.flight.panel_duo 1 1 (angle a)).real
  · simpa only [Phase.move_neg,Phase.move_angle,showAt,script] using
      (h.flight.panel_duo 1 1 (-angle a)).real
  · intro t; simp only [script,reVec,show_base,Complex.one_re]
  · intro t; simp only [script,reVec,show_base,Complex.one_re]

theorem encodes (E : EdgeSystem k) (hs : B.Small) (hr : B.detects r) :
    (B.script E r).Encodes E := by
  refine ⟨fun _ hv => B.regularity E hv,?_,?_⟩
  · rintro v hv ⟨u,hu⟩
    obtain ⟨_,_,_,_,h⟩ := B.accept (E := E) hv hu
    obtain ⟨_,h⟩ := h.run
    obtain ⟨a,ha,h⟩ := h.normalize
    obtain ⟨c,hc⟩ := h.itinerary ha hs hv
    exact ⟨hc.aperiodic h hv,_,hc.path,(hc.record h).plays hs hr⟩
  · intro s he
    obtain ⟨v,hv,x,z,h⟩ := make hs he
    exact ⟨v,hv,h.plays hs hr⟩

theorem line (E : EdgeSystem k) :
    ∃ L : Line, ∀ s ∈ Icc (0:ℝ) 1, L.dynamics s ∧ (¬UES (L.pair s) ↔ E.Path s) := by
  obtain ⟨B,hB⟩ := choose_bank (show large (2*k+6) k from le_rfl)
  obtain ⟨r,hr⟩ := B.select
  exact (encodes E hB hr).realizes

end Setup
end SwitchingUES.Waves
