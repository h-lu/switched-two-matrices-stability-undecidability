module

public import SwitchingUES.Proof.Itinerary

/-! An almost-everywhere period advances a flight with exactly the same governing law. The pilot comparison forces an integral number of half-turns. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k}
    {x : PathP n} {v : Law} {z : Trace} {a t T : ℝ}

theorem motion_advance {I : Type} [Fintype I] [Nonempty I] {A : FieldOp I} {l : ℝ → Vec I}
    (ha : Pencil A) (hv : Control v) (h : Motion A v l) (ht : 0 ≤ T)
    (hp : ∀ᵐ t ∂time, v (t+T) = v t) : Motion A v (fun t => l (t+T)) := by
  refine ⟨fun i u hu => ?_,?_⟩
  · let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
    have hb := hull_cap (ha.hull hv)
    apply (index_ac (mv_ac (Scheme.pack l 0) (hb.offset_ac ht hu)) (Scheme.num I i)).congr
    rw [uIcc_of_le hu]
    intro r hr
    have e := hb.transition.2.2 _ (ha.to_solves h) _ (add_nonneg hr.1 ht)
    simpa only [Scheme.pack,Function.comp_apply,Equiv.symm_apply_apply,SwitchingUES.shift] using congrFun e.symm (Scheme.num I i)
  · filter_upwards [(shift_qmp ht).ae h.der,hp] with r hr he
    intro i
    rw [← he]
    exact (hr i).comp_add_const _ _

theorem Flight.advance {U : Bank n} (hx : Flight U v x z) (hv : Control v) (ht : 0 ≤ T)
    (hp : ∀ᵐ t ∂time, v (t+T) = v t) :
    Flight U v (fun t => x (t+T)) (fun t => z (t+T)) := by
  have h := hx.duo 1
  exact duo_flight (l := fun t => lhs 1 (x (t+T)) (z (t+T)))
    ⟨motion_advance U.left_aff hv h.real ht hp,motion_advance U.left_aff hv h.imag ht hp⟩

theorem angle_period (ht : 0 < T) (hp : angle (a+T) = angle a ∨ angle (a+T) = -angle a) :
    ∃ m : ℕ, 0 < m ∧ T = m*Real.pi := by
  have ez : Real.sin T = 0 := by
    have e : angle T = angle 0 ∨ angle T = -angle 0 := by
      have u := hp.imp (congrArg (fun p : Phase => p.move (-a)))
        (congrArg (fun p : Phase => p.move (-a)))
      simpa only [Phase.move_neg,Phase.move_angle,add_neg_cancel,show a+T+ -a = T by ring] using u
    apply Complex.ofReal_eq_zero.mp
    change angle T true = 0
    rcases e with e|e <;> rw [e] <;> simp
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp ez
  have e : (0:ℝ) < (m:ℝ) := pos_of_mul_pos_left (hm.trans_gt ht) Real.pi_pos.le
  have hn : 0 < m := by exact_mod_cast e
  exact ⟨m.toNat,by omega,by rw [← hm,← Int.cast_natCast,Int.toNat_of_nonneg hn.le]⟩

namespace Setup

theorem Run.period (h : B.Run E v a x z) (hv : Control v) (ht : 0 < T)
    (hp : ∀ᵐ t ∂time, v (t+T) = v t) :
    (∃ m : ℕ, 0 < m ∧ T = m*Real.pi) ∧ ∀ t, 0 ≤ t → x t = x (t+T) := by
  have hi : B.Fits (angle (a+T)) (fun t => x (t+T)) := by
    intro t hr hw
    rw [Phase.move_angle,show a+T+t = a+(t+T) by ring,← Phase.move_angle] at hw ⊢
    exact h.fits _ (add_pos hr ht) hw
  obtain ⟨u,e⟩ := B.compare (Phase.circle_angle a) (Phase.circle_angle (a+T)) h.flight
    (h.flight.advance hv ht.le hp) h.fits hi
  exact ⟨angle_period ht u,fun r hr => (e r hr).1⟩

theorem Itinerary.aperiodic {c : ℕ → Data k} (hi : B.Itinerary E x a c)
    (h : B.Run E v a x z) (hv : Control v) : ¬ Repeats v := by
  rintro ⟨T,ht,hp⟩
  obtain ⟨⟨m,hm,rfl⟩,e⟩ := h.period hv ht hp
  let r := Real.pi / 2 - offset a (0+1)
  have hr : 0 ≤ r := sub_nonneg.mpr ((offset_neg hi.phase.2 0).le.trans (by positivity))
  have hq : Real.pi / 2 ∈ Icc 0 Real.pi :=
    ⟨by positivity,by linarith [Real.pi_pos]⟩
  have eu : offset a (0+1) + r = Real.pi/2 := by unfold r; ring
  have ev : offset a (m+1) + (r + m*Real.pi) = Real.pi/2 := by
    unfold r offset; push_cast; ring
  have he := e r hr
  rw [(hi.arc (0+1)).state r hr (by rw [eu]; exact hq),
    (hi.arc (m+1)).state _ (add_nonneg hr ht.le) (by rw [ev]; exact hq),eu,ev] at he
  have ec := B.position_inj (show Real.sin (Real.pi/2) ≠ 0 by simp) he
  have hg : c (0+1) = c (m+1) := funext fun i => Complex.ofReal_injective (congrFun ec i)
  exact hm.ne (hi.injective (a₁ := 0) (a₂ := m) (congrArg (fun d => group d false) hg))

end Setup
end SwitchingUES.Waves
