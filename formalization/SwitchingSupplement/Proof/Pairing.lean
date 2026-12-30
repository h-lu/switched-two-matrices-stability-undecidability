module

public import SwitchingSupplement.Proof.Gates

/-! The nine edge cases using the verified node encoding and endpoints of TableGraph, now with the comparison step. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers
variable {X J : Type} {V : X → J → ℝ} {f c r₀ : X → I}

def testAt (u : Prog) (s : I) (P : Bool → I → Prop) (w v : Work) : Row → Prop
  | .push | .pop => Step u s.val P w v
  | _ => True

def pairing (u : Prog) (s : I) (P : Bool → I → Prop) (x y : CodeVec) : Prop :=
  ∃ i a b r w v, testAt u s P w v i ∧
    nodeCode (ends u a b r w v i).1 = x ∧ nodeCode (ends u a b r w v i).2 = y

theorem pairing_iff (u : Prog) (s : I) (P : Bool → I → Prop) (x y : CodeVec) :
    pairing u s P x y ↔ ∃ n m, Edge digits (engine u s.val P) n m ∧
      nodeCode n = x ∧ nodeCode m = y := by
  constructor
  · rintro ⟨i,a,b,r,w,v,h,rfl,rfl⟩
    refine ⟨_,_,?_,rfl,rfl⟩
    cases i with
    | reserve => exact .reserve a b r w
    | cross => exact .cross a b r w
    | push => exact .push a b r h
    | call => exact .call a b r w
    | ret => exact .ret a b r w
    | revCall => exact .revCall a b r w
    | back => exact .back a b r w
    | pop => exact .pop a b r h
    | restore => exact .restore a b r w
  · rintro ⟨n,m,h,rfl,rfl⟩
    cases h with
    | reserve a b r w => exact ⟨.reserve,a,b,r,w,w,trivial,rfl,rfl⟩
    | cross a b r w => exact ⟨.cross,a,b,r,w,w,trivial,rfl,rfl⟩
    | @push a b r w v h => exact ⟨.push,a,b,r,w,v,h,rfl,rfl⟩
    | call a b r w => exact ⟨.call,a,b,r,w,w,trivial,rfl,rfl⟩
    | ret a b r w => exact ⟨.ret,a,b,r,w,w,trivial,rfl,rfl⟩
    | revCall a b r w => exact ⟨.revCall,a,b,r,w,w,trivial,rfl,rfl⟩
    | back a b r w => exact ⟨.back,a,b,r,w,w,trivial,rfl,rfl⟩
    | @pop a b r w v h => exact ⟨.pop,a,b,r,w,v,h,rfl,rfl⟩
    | restore a b r w => exact ⟨.restore,a,b,r,w,w,trivial,rfl,rfl⟩


theorem tableTest (u : Prog) (i : Row) {w v : X → Work} (hc : Wire V c)
    (hs : Wire V r₀) (h : Wire V f) (hw : WorkW V w) (hv : WorkW V v) :
    Gate V (fun x => testAt u (f x) (selectGuard (c x) (r₀ x)) (w x) (v x) i) := by
  cases i <;> first | exact Gate.constant _ True |
    exact (WorkW.stepW u h hw hv).or (restartW u hc hs hw hv)

theorem pairing_gate (u : Prog) {y z : X → CodeVec} (hs : Wire V f)
    (hy : ArrayW V y) (hz : ArrayW V z)
    (hc : Wire V c) (hr₀ : Wire V r₀) :
    Gate V (fun x => pairing u (f x) (selectGuard (c x) (r₀ x)) (y x) (z x)) := by
  unfold pairing
  apply Gate.finite
  intro i
  apply Gate.bind Registers.single
  apply Gate.bind Registers.single
  apply Gate.bind Registers.single
  apply Gate.bind workBox
  apply Gate.bind workBox
  have hw := (WorkW.bound (V := extend (extend (extend V Registers.single) Registers.single) Registers.single)).fst workBox
  have hv := WorkW.bound (V := extend (extend (extend (extend V Registers.single) Registers.single) Registers.single) workBox)
  have ha := ((((Wire.bound (V := V)).fst Registers.single).fst Registers.single).fst workBox).fst workBox
  have hb := (((Wire.bound (V := extend V Registers.single)).fst Registers.single).fst workBox).fst workBox
  have hr := ((Wire.bound (V := extend (extend V Registers.single) Registers.single)).fst workBox).fst workBox
  obtain ⟨h₁,h₂⟩ := rowW u i ha hb hr hw hv
  exact (tableTest u i (((((hc.fst _).fst _).fst _).fst _).fst _) (((((hr₀.fst _).fst _).fst _).fst _).fst _) (((((hs.fst _).fst _).fst _).fst _).fst _) hw hv).and
    ((h₁.eq (((((hy.fst _).fst _).fst _).fst _).fst _)).and
      (h₂.eq (((((hz.fst _).fst _).fst _).fst _).fst _)))


variable {d : ℕ} {s : Point (d+1)}
def entry (d : ℕ) : I := ⟨point d, by
  have r : (8:ℝ) ≤ 2^(d+3) :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  exact ⟨by unfold point; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩⟩

def graph (u : Prog) (h : s ∈ Supplement.cube (d+1)) (x y : CodeVec) :=
  ∃ i : Fin (d+1), pairing u (entry d) (selectGuard (laneAt i) (paramAt h i)) x y

theorem graph_iff (u : Prog) (h : s ∈ Supplement.cube (d+1)) (x y : CodeVec) :
    graph u h x y ↔ pairing u (entry d) (Guard s) x y := by
  have casesAt (i : Row) (w v : Work) : testAt u (entry d) (Guard s) w v i ↔
      ∃ j : Fin (d+1), testAt u (entry d) (selectGuard (laneAt j) (paramAt h j)) w v i := by
    cases i <;> first | exact choices h u _ w v | exact iff_of_true trivial ⟨0,trivial⟩
  constructor
  · rintro ⟨j,i,a,b,r,w,v,g,e⟩
    exact ⟨i,a,b,r,w,v,(casesAt _ _ _).mpr ⟨j,g⟩,e⟩
  rintro ⟨i,a,b,r,w,v,g,e⟩
  obtain ⟨j,hj⟩ := (casesAt _ _ _).mp g
  exact ⟨j,i,a,b,r,w,v,hj,e⟩

theorem paths (u : Prog) (hu : Computes u) (h : s ∈ Supplement.cube (d+1)) :
    Endless (graph u h) ↔ s ∈ universalClosed d := by
  rw [← recognizes hu h]
  have e (x y) := (graph_iff u h x y).trans (pairing_iff _ _ _ _ _)
  constructor
  · rintro ⟨f,hf⟩
    choose n m h hn hm using fun i => (e _ _).mp (hf i)
    refine ⟨n,fun i => ?_⟩
    rw [← node_inj ((hm i).trans (hn (i+1)).symm)]
    exact h i
  rintro ⟨f,hf⟩
  exact ⟨fun n => nodeCode (f n), fun n => (e _ _).mpr ⟨_,_,hf n,rfl,rfl⟩⟩

end SwitchingUES.Supplement.Scanner
