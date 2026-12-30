module

public import SwitchingUES.Proof.RealClock

/-! Half-turn covariance of the entire forced motion, with the sign and the endpoint order both changed. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {n k : ℕ}

theorem Phase.osc_neg (p : Phase) (i : Bool) : (-p).osc i = -p.osc i := by
  apply series_eq (t := 0)
  exact Eventually.of_forall fun t => by
    rw [map_neg]
    exact congrFun (p.move_neg t) i

theorem marker_neg (n : ℕ) (c w : Series) : marker n (-c) (-w) = marker n c w := by
  rw [marker,marker,Odd.neg_pow (show Odd (2*n+5) from ⟨n+2,by omega⟩),neg_mul_neg]

def weighted (S : Gain) (a : Slot k → ℂ) (i : Slot k) := a i * (S.weight i:ℂ)

theorem sum_columns (S : Gain) (n : ℕ) (p : Phase) (c : Slot k → ℂ) :
    combine c (S.column n p) = weighted S c none • p.osc true ^ (2*n+1) +
      combine (weighted S c ∘ some) (datum n (p.osc false) (p.osc true)) := by
  rw [combine,Fintype.sum_option]
  simp only [Gain.column,clockRow,raw,Option.elim,mul_smul,weighted,combine,Function.comp_apply]

theorem Gain.neg (S : Gain) (n : ℕ) (p : Phase) (a : Data k) :
    S.pulse n (-p) (cx (exchange a)) = S.pulse n p (cx a) := by
  rw [pulse,pulse,guide,guide,sum_columns,sum_columns,Phase.osc_neg,Phase.osc_neg,marker_neg,
    Odd.neg_pow (show Odd (2*n+1) from ⟨n,rfl⟩),combine_data,combine_data]
  simp only [weighted,cx,exchange,Option.elim,Function.comp_apply,Complex.ofReal_neg,
    neg_mul,neg_smul,smul_neg,neg_neg,Bool.not_true,Bool.not_false,weight]
  rw [add_comm (∑ _ : Fin k, _) (∑ _ : Fin k, _)]

namespace Setup
variable (B : Setup n k)

theorem exchange_pos (p : Phase) (c : Data k) :
    B.position (-p) (cx (exchange c)) = B.position p (cx c) := by
  simpa only [Phase.start] using
    (B.pos_move (-p) 0 (cx (exchange c))).trans
      (by rw [B.S.neg]; simpa only [Phase.start] using (B.pos_move p 0 (cx c)).symm)

theorem Run.rephase {B : Setup n k} {a b : ℝ} {E : EdgeSystem k} {v : Law}
    {x : PathP n} {z : Trace} (h : B.Run E v a x z)
    (e : angle b = angle a ∨ angle b = -angle a) : B.Run E v b x z := by
  refine ⟨h.flight,h.norm,h.real,fun t ht hw => ?_⟩
  have he : angle (b+t) = angle (a+t) ∨ angle (b+t) = -angle (a+t) := by
    rw [← Phase.move_angle,← Phase.move_angle]
    rcases e with e|e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e,Phase.move_neg])
  have hs : angle (b+t) true ≠ 0 := by
    simpa only [Phase.angle_s,ne_eq,Complex.ofReal_eq_zero]
  have ha : Real.sin (a+t) ≠ 0 := by
    intro hz
    rcases he with e|e <;> apply hs <;> rw [e] <;>
      simp only [Pi.neg_apply,Phase.angle_s,hz,Complex.ofReal_zero,neg_zero]
  obtain ⟨c,hc,hx⟩ := h.edge t ht ha
  rcases he with e|e
  · exact ⟨c,hc,by rw [e,hx]⟩
  · exact ⟨exchange c,hc.turn,by rw [e,B.exchange_pos,hx]⟩

end Setup
end SwitchingUES.Waves
