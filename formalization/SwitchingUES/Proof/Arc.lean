module

public import SwitchingUES.Proof.Costs

/-! Constancy on each open half-turn and extension to its endpoints, including the possibly truncated first interval. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors

variable {B} {E : EdgeSystem k} {a b : ℝ} {c : Data k}

theorem pos_der (B : Setup n k) (a : ℝ) (c : Data k) (t : ℝ) (i : Ax n) :
    HasDerivAt (fun r => B.position (angle (a+r)) (cx c) i)
      (B.U.rotate (B.position (angle (a+t)) (cx c)) i +
        pin i * B.thrust (angle (a+t)) (cx c)) t := by
  simp only [← Phase.move_angle,B.pos_move,B.thrust_move]
  rw [← B.U.driven]
  exact state_der _ _ _ _

theorem pos_cont (B : Setup n k) (a : ℝ) (c : Data k) :
    Continuous (fun r => B.position (angle (a+r)) (cx c)) :=
  continuous_pi fun i => continuous_iff_continuousAt.mpr fun r => (B.pos_der a c r i).continuousAt

theorem thrust_cont (B : Setup n k) (a : ℝ) (c : Data k) :
    Continuous (fun r => B.thrust (angle (a+r)) (cx c)) := by
  simp only [← Phase.move_angle,B.thrust_move,B.U.force_eval]
  exact cont_ev _

theorem rate_cont (B : Setup n k) (a : ℝ) (c : Data k) :
    Continuous (fun r => B.rate (a+r) c) := Complex.continuous_re.comp (B.thrust_cont a c)

structure Arc (B : Setup n k) (E : EdgeSystem k) (x : PathP n) (a : ℝ) (c : Data k) : Prop where
  valid : Valid E c
  state : ∀ r, 0 ≤ r → a+r ∈ Icc 0 Real.pi → x r = B.position (angle (a+r)) (cx c)

def startAt (a : ℝ) := max 0 (-a)
def endAt (a : ℝ) := Real.pi-a

theorem arc_lt (h : a < Real.pi) : startAt a < endAt a := by
  unfold startAt endAt
  exact max_lt (by linarith) (by linarith [Real.pi_pos])

theorem inside : t ∈ Ioo (startAt a) (endAt a) ↔ 0 < t ∧ a+t ∈ Ioo 0 Real.pi := by
  simp only [mem_Ioo,startAt,endAt,max_lt_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_⟩; exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨_,_,_⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem closed_arc : t ∈ Icc (startAt a) (endAt a) ↔ 0 ≤ t ∧ a+t ∈ Icc 0 Real.pi := by
  simp only [mem_Icc,startAt,endAt,max_le_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_⟩; exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨_,_,_⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem sin_ne (ht : t ∈ Ioo (startAt a) (endAt a)) : Real.sin (a+t) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (inside.mp ht).2.1 (inside.mp ht).2.2).ne'

theorem c_reg_on {f : Trace} (h : CReg f) (ha : a < Real.pi) :
    ContinuousOn f (Icc (startAt a) (endAt a)) := by
  have hs : 0 ≤ startAt a := le_max_left _ _
  have ht := hs.trans (arc_lt ha).le
  have e := (h _ ht).continuousOn
  rw [Set.uIcc_of_le ht] at e
  exact e.mono (Icc_subset_Icc hs le_rfl)

theorem Run.open_arc (h : B.Run E v a x z) (ha : a < Real.pi) :
    ∃ c, Valid E c ∧ ∀ r ∈ Ioo (startAt a) (endAt a), x r = B.position (angle (a+r)) (cx c) := by
  let S := Ioo (startAt a) (endAt a)
  let P (r : ℝ) (d : Slot k → ℂ) := x r = B.position (angle (a+r)) d
  have loc (r) (hr : r ∈ S) : ∀ᶠ u in 𝓝[S] r, ∀ d, P r d ↔ P u d := by
    have hw := sin_ne hr
    obtain ⟨d,hd⟩ := B.read (Phase.circle_angle a) (inside.mp hr).1
      (by simpa only [Phase.move_angle,Phase.angle_s,ne_eq,Complex.ofReal_eq_zero])
      h.flight.driven h.fits
    simp only [Phase.move_angle] at hd
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with u hu hs
    intro b
    unfold P
    rw [hd.self_of_nhds,hu,(B.position_inj hw).eq_iff,(B.position_inj (sin_ne hs)).eq_iff]
  obtain ⟨t,ht⟩ := exists_between (arc_lt ha)
  obtain ⟨c,hc,he⟩ := h.edge t (inside.mp ht).1.le (sin_ne ht)
  refine ⟨c,hc,fun r hr => ?_⟩
  have e := isPreconnected_Ioo.induction₂ (fun b r => ∀ d, P b d ↔ P r d)
    loc (fun _ _ _ _ _ _ g k d => (g d).trans (k d))
    (fun _ _ _ _ g d => (g d).symm) ht hr
  exact (e _).mp he

theorem Run.arc (h : B.Run E v a x z) (ha : a < Real.pi) : ∃ c, B.Arc E x a c := by
  obtain ⟨c,hc,e⟩ := h.open_arc ha
  refine ⟨c,hc,fun r hr hs => ?_⟩
  have hu := closed_arc.mpr ⟨hr,hs⟩
  have hn : (𝓝[Ioo (startAt a) (endAt a)] r).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo (arc_lt ha).ne])
  have hx := (continuousOn_pi (f := x)).mpr fun i => c_reg_on (h.flight.px i) ha
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hx r hu).mono Ioo_subset_Icc_self).tendsto (B.pos_cont a c).continuousAt.continuousWithinAt.tendsto
    (eventually_mem_nhdsWithin.mono fun t ht => e t ht)

end Setup
end SwitchingUES.Waves
