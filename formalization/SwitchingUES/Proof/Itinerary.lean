module

public import SwitchingUES.Proof.ArcIndex

/-! Read the infinite directed path after the first contact. All samples, including the initial partial arc, carry its parameter. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {E : EdgeSystem k} {a s : ℝ} {c : ℕ → Data k}

structure Itinerary (B : Setup n k) (E : EdgeSystem k) (x : PathP n)
    (a : ℝ) (c : ℕ → Data k) : Prop where
  phase : a ∈ Ico 0 Real.pi
  arc : ∀ i, B.Arc E x (offset a i) (c i)
  positive : ∀ i, c (i+1) none = 1

theorem Run.itinerary (h : B.Run E v a x z) (ha : a ∈ Ico 0 Real.pi)
    (hs : B.Small) (hv : Control v) : ∃ c, B.Itinerary E x a c := by
  choose c hc using fun i => (h.row i).arc (offset_lt ha.2 i)
  exact ⟨c,ha,hc,fun i => (h.row (i+1)).orientation hs hv (hc _) (offset_neg ha.2 i).le⟩

namespace Itinerary
variable (h : B.Itinerary E x a c)
include h

theorem link (i : ℕ) : group (c i) true = group (c (i+1)) false :=
  (h.arc i).link (by rw [← offset_succ]; exact h.arc _) (offset_lt h.phase.2 i)

theorem follows (i : ℕ) :
    E.F (group (c (i+1)) false) (group (c (i+2)) false) = 0 := by
  rw [← h.link (i+1)]
  exact (h.arc _).valid.pos (h.positive i)

theorem injective : Function.Injective (fun i => group (c (i+1)) false) :=
  E.acyclic _ h.follows

theorem same (i : ℕ) : group (c i) false E.rho = group (c 0) false E.rho := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← h.link i,← (h.arc i).valid.coord,ih]

theorem path : E.Path (group (c 0) false E.rho) :=
  ⟨fun i => group (c (i+1)) false,h.follows,fun _ => h.same _⟩

theorem sample (t : ℝ) (ht : 0 ≤ t) :
    ∃ d, Valid E d ∧ group d false E.rho = group (c 0) false E.rho ∧
      x t = B.position (angle (a+t)) (cx d) := by
  let i := segment (a+t)
  have hd := (h.arc i).valid
  have he := (h.arc i).state _ ht (Ico_subset_Icc_self (segment_of h.phase.1 ht))
  rcases offset_time a t i with e|e
  · exact ⟨_,hd,h.same i,by rw [he,e]⟩
  · refine ⟨exchange (c i),hd.turn,hd.coord.symm.trans (h.same i),?_⟩
    rw [he,e,← B.exchange_pos (angle (a+t)) (exchange (c i)),exchange_twice]

end Itinerary

structure Record (B : Setup n k) (E : EdgeSystem k) (v : Law)
    (a : ℝ) (x : PathP n) (z : Trace) (s : ℝ) : Prop extends B.Run E v a x z where
  phase : a ∈ Ico 0 Real.pi
  sample : ∀ t, 0 ≤ t → ∃ d, Valid E d ∧ group d false E.rho = s ∧
    x t = B.position (angle (a+t)) (cx d)

theorem Itinerary.record (hi : B.Itinerary E x a c) (h : B.Run E v a x z) :
    B.Record E v a x z (group (c 0) false E.rho) :=
  ⟨h,hi.phase,hi.sample⟩

end Setup
end SwitchingUES.Waves
