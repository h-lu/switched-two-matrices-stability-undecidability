module

public import SwitchingUES.Proof.HalfTurn

/-! At each contact the retained endpoint group is exactly equivalent to the state. This gives continuity in both directions of the edge construction. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors

theorem equal_pos (p : Phase) (b c : Slot k → ℂ) :
    B.position p b = B.position p c ↔
      Van 0 (2*n) (combine (b-c) (B.S.column n p)) := by
  rw [position,position,add_right_inj,← sub_eq_zero,← Matrix.mulVec_sub]
  have e := B.M_move p 0 (b-c)
  rw [Phase.start] at e
  rw [e]
  exact ⟨B.U.state_zero,B.U.state_flat⟩

theorem initial (a b : Data k) :
    B.position (angle 0) (cx a) = B.position (angle 0) (cx b) ↔
      group a false = group b false := by
  let c := (angle 0).osc false
  let w := (angle 0).osc true
  let d := weighted B.S (cx a - cx b)
  have ec : ev 0 c = 1 := by
    change (angle 0).move 0 false = 1; simp
  have ew : ev 0 w = 0 := by
    change (angle 0).move 0 true = 0; simp
  have hd : ev 0 (D w) ≠ 0 := by unfold w; rw [Phase.D_s,ec]; exact one_ne_zero
  have hc : ev 0 (D c) = 0 := by unfold c; rw [Phase.D_c,map_neg,ew,neg_zero]
  have hs : Van 0 (2*n) (d none • w^(2*n+1)) :=
    ((van_exact ew hd _).1.mono (by omega)).scale _
  have df (j : Fin k) : d (some (false,j)) = 0 ↔ group a false j = group b false j := by
    let i : Slot k := some (false,j)
    have he : (B.S.weight i:ℂ) ≠ 0 := by exact_mod_cast (B.S.weight_pos i).ne'
    change (((a i:ℂ) - b i) * B.S.weight i = 0) ↔ a i = b i
    rw [mul_eq_zero,or_iff_left he,sub_eq_zero,Complex.ofReal_inj]
  rw [B.equal_pos,sum_columns]
  change Van 0 (2*n) (d none • w^(2*n+1) + combine (d ∘ some) (datum n c w)) ↔ _
  constructor
  · intro h
    have u := h.sub hs
    rw [add_sub_cancel_left] at u
    have e := retain B.big _ ec ew hd hc u
    exact funext fun j => (df j).mp (e j)
  · intro h
    apply hs.add
    rw [combine_data]
    apply Van.add
    · exact Van.sum _ _ fun j _ => (branch_hidden ec hc _ _).scale _
    · have e (j : Fin k) : (d ∘ some) (false,j) = 0 := (df j).mpr (congrFun h j)
      exact Van.sum _ _ fun j _ => by
        rw [e,zero_smul]
        exact fun i _ => by simp [jets]

theorem join (a b : Data k) :
    B.position (angle Real.pi) (cx a) = B.position (angle 0) (cx b) ↔
      group a true = group b false := by
  have he : angle Real.pi = -angle 0 := by simpa using Phase.angle_pi 0
  rw [he]
  have e := B.exchange_pos (angle 0) (exchange a)
  rw [exchange_twice] at e
  rw [e,B.initial]; rfl

end Setup
end SwitchingUES.Waves
