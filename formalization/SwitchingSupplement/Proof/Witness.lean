module

public import SwitchingSupplement.Proof.Trajectory

/-! Simultaneous parameter recovery on finite or infinite time intervals. Every nonzero silent trajectory carries the same infinite graph path. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves
open scoped Classical

variable {d k n m r : ℕ} {B : Setup n k} {S : Graph.System d k}
  {W : TestRows (GridIx n) (m+1) r} {R : BankRows d n (grade m)}
  {j : Fin (d+1) → Fin n} {x : PathP n} {z : Trace} {v : Law} {s : Point (d+1)} {a t : ℝ}


open Setup

def DataAt (B : Setup n k) (S : Graph.System d k) (x : PathP n) (z : Trace)
    (a t : ℝ) (s : Point (d+1)) :=
  cx (reVec (x t)) = x t ∧ ((z t).re:ℂ) = z t ∧ energy (x t) (z t) = 1 ∧
  ∃ c, Valid (S.E 0) c ∧ (∀ i, group c false (S.E i).rho = s i) ∧
    x t = B.position (angle (a+t)) (cx c)

theorem DataAt.outputs (h : DataAt B S x z a t s)
    (hw : certified B (S.E 0) W) (hr : senses B S j R) :
    (∀ b, (machine B.U j W R).C b (traj m x z a t) = 0) ∧
    (∀ i, act (R (port i)) (traj m x z a t) = s i * act (R root) (traj m x z a t)) ∧
    (Real.sin (a+t) ≠ 0 → 0 < act (R root) (traj m x z a t)) := by
  obtain ⟨hx,hz,he,c,hc,hs,hp⟩ := h
  have ap : x t = B.position (-angle (a+t)) (cx (exchange c)) :=
    hp.trans (B.exchange_pos ..).symm
  have ep := (cx_panel hx hz (angle_real (a+t))).trans
    (congrArg (fun u => showAt u (z t) (angle (a+t))) hp)
  have em := (cx_panel hx hz (cx_minus (a+t))).trans
    (congrArg (fun u => showAt u (z t) (-angle (a+t))) ap)
  have b := Phase.circle_angle (a+t)
  refine ⟨(output_eq _).mpr (screen_average (hw.1.1 _ ⟨_,_,_,b,hc,by rw [← hp]; exact he,ep⟩)
    (hw.1.1 _ ⟨_,_,_,b.neg,hc.turn,by rw [← ap]; exact he,em⟩) (flip_re _ _ _) signs_sq),?_⟩
  obtain ⟨_,gp,fp⟩ := hr.2 _ _ _ _ b ep
  obtain ⟨hm,_,fm⟩ := hr.2 _ _ _ _ b.neg em
  have ar (u) : act (R u) (traj m x z a t) =
      (2:ℝ)⁻¹ * (read R (panelAt x z (angle (a+t)) t) u +
        read R (panelAt x z (-angle (a+t)) t) u) := by
    rw [traj,pairAvg,(form _).scale,(form _).plus]; rfl
  simp only [ar,panelAt]
  constructor
  · intro i
    have e := ((Graph.valid S i c).mpr hc).coord
    rw [fp i,fm i,exchange_group,Bool.not_false,← e,hs]
    ring
  intro hn
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
    (gp (by rw [Phase.angle_s]; exact_mod_cast hn)) hm)

theorem track {T : Set ℝ} (h : Flight B.U v x z) (hw : certified B (S.E 0) W)
    (hr : senses B S j R) (g : ∀ t ∈ T, DataAt B S x z a t s) :
    (machine B.U j W R).Track v (traj m x z a) s T :=
  ⟨moving h _ _,traj_key,traj_jets h hr,fun t ht => ((g t ht).outputs hw hr).1,
    fun t ht => ((g t ht).outputs hw hr).2.1⟩

theorem rigid (hv : Control v) (hb : B.Small) (hw : certified B (S.E 0) W)
    (hr : senses B S j R) (hj : Function.Injective j)
    (h : B.Record (S.E 0) v a x z (s 0)) (g : ∀ t ∈ Ici (0:ℝ), DataAt B S x z a t s) :
    (machine B.U j W R).Rigid v (traj m x z a) s := by
  have e := track h.flight hw hr g
  obtain ⟨t,ht,ha⟩ := h.active hb
  refine ⟨e,fun y hy => quiet.spans B.U.grid_aff hv (quiet_iff.mp e.quiet) e.ne
    (good hw.2 hv) signs_base (quiet_iff.mp hy),?_,?_,?_⟩
  · intro ez
    obtain ⟨u,hu,eu⟩ := (ha.and (near_time ht ez)).exists
    rw [traj_Z] at eu
    exact hu.1 eu
  · exact present h hb (fun t ht => ((g t ht).outputs hw hr).2.2)
  intro c hc
  apply independent_cos (t := t) (a := a) (B.U.w ∘ j) (B.U.inj.comp hj)
    (fun i => lt_of_le_of_lt (Nat.zero_le _) (B.U.high _)) c
  filter_upwards [ha,near_time ht hc] with r ha he
  apply (mul_eq_zero.mp _).resolve_left (left_ne_zero_of_mul ha.1)
  simp only [traj_R hr] at he
  exact he

def selected (S : Graph.System d k) (c : ℕ → Waves.Data k) : Point (d+1) :=
  fun i => group (c 0) false (S.E i).rho

variable {c : ℕ → Waves.Data k}

theorem stays (h : B.Itinerary (S.E 0) x a c) (l : ℕ) (i : Fin (d+1)) :
    group (c l) false (S.E i).rho = selected S c i := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← h.link l,← ((Graph.valid S i _).mpr (h.arc l).valid).coord,ih]

theorem selects (h : B.Itinerary (S.E 0) x a c) : selected S c ∈ universalClosed d := by
  have hi (i) : selected S c i ∈ Icc (0:ℝ) 1 := by
    rw [← stays h 1 i]
    have e := h.follows 0
    rw [← S.same i] at e
    exact ((S.E i).parameter e).1
  have b : selected S c ∈ cube (d+1) := ⟨fun i => (hi i).1,fun i => (hi i).2⟩
  exact (S.reads _ b).mp ⟨_,h.follows,fun _ => stays h _⟩

theorem info (h : B.Itinerary (S.E 0) x a c) (g : B.Run (S.E 0) v a x z)
    (ht : 0 ≤ t) : DataAt B S x z a t (selected S c) := by
  refine ⟨(g.real t ht).1,(g.real t ht).2,(g.flight.fixed ht).trans g.norm,?_⟩
  let l := segment (a+t)
  have hd := (h.arc l).valid
  have he := (h.arc l).state _ ht (Ico_subset_Icc_self (segment_of h.phase.1 ht))
  rcases offset_time a t l with e|e
  · exact ⟨_,hd,stays h l,by rw [he,e]⟩
  refine ⟨exchange (c l),hd.turn,fun i =>
    ((Graph.valid S i _).mpr hd).coord.symm.trans (stays h l i),?_⟩
  rw [he,e,← B.exchange_pos (angle (a+t)) (exchange (c l)),exchange_twice]

theorem recover (hb : B.Small) (hw : certified B (S.E 0) W)
    (hr : senses B S j R) (hj : Function.Injective j) (hv : Control v)
    {y : ℝ → Vec (Space n m)} (q : (machine B.U j W R).Quiet v y) (hy : y 0 ≠ 0) :
    ¬ Repeats v ∧ ∃ s ∈ universalClosed d, ∃ u, (machine B.U j W R).Rigid v u s := by
  obtain ⟨_,_,_,g⟩ := hw.accept hv (quiet_iff.mp q) hy
  obtain ⟨_,g⟩ := g.run
  obtain ⟨a,ha,g⟩ := g.normalize
  obtain ⟨c,hc⟩ := g.itinerary ha hb hv
  exact ⟨hc.aperiodic g hv,_,selects hc,_,rigid hv hb hw hr hj (hc.record g)
    (fun _ ht => info hc g ht)⟩

end SwitchingUES.Supplement.Lift
