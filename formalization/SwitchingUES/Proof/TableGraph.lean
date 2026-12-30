module

public import SwitchingUES.Proof.NodeCode

/-! Table 1 as a finite union of guarded pairs. The equivalence is checked in both directions against Edge. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)

variable {X J A : Type} {V : X → J → ℝ} {f g : X → I}

set_option backward.isDefEq.respectTransparency false in
inductive Row
| reserve | cross | push | call | ret | revCall | back | pop | restore
deriving Fintype

def ends (u : Prog) (a b r : I) (w v : Work) : Row → Marked × Marked
  | .reserve => (make .e (digits.one a) b r w,
      make .l a (digits.mark b) r (start u w))
  | .cross => (make .l (digits.mark a) b r w,
      make .d (digits.mark a) b r w)
  | .push => (make .l (digits.one a) b r w,
      make .p a (digits.one b) r v)
  | .call => (make .p a (digits.one b) r w,
      make .e (digits.one b) a (digits.one r) w)
  | .ret => (make .x (digits.one b) a (digits.one r) w,
      make .l a (digits.one b) r w)
  | .revCall => (make .d a (digits.one b) r w,
      make .e (digits.one b) a (digits.mark r) w)
  | .back => (make .x (digits.one b) a (digits.mark r) w,
      make .q a (digits.one b) r w)
  | .pop => (make .q a (digits.one b) r v,
      make .d (digits.one a) b r w)
  | .restore => (make .d a (digits.mark b) r (start u w),
      make .x (digits.one a) b r w)

def testRow (u : Prog) (s : I) (w v : Work) : Row → Prop
  | .push | .pop => step u s.val w v
  | _ => True

def links (u : Prog) (s : I) (x y : CodeVec) : Prop :=
  ∃ i a b r w v, testRow u s w v i ∧
    nodeCode (ends u a b r w v i).1 = x ∧ nodeCode (ends u a b r w v i).2 = y

theorem links_iff (u : Prog) (s : I) (x y : CodeVec) :
    links u s x y ↔ ∃ n m, Edge digits (machine u s.val) n m ∧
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

theorem rowW (u : Prog) (i : Row) {a b r : X → I} {w v : X → Work}
    (ha : Wire V a) (hb : Wire V b) (hr : Wire V r) (hw : WorkW V w) (hv : WorkW V v) :
    ArrayW V (fun x => nodeCode (ends u (a x) (b x) (r x) (w x) (v x) i).1) ∧
    ArrayW V (fun x => nodeCode (ends u (a x) (b x) (r x) (w x) (v x) i).2) := by
  cases i with
  | reserve => exact ⟨makeW .e ha.one hb hr hw, makeW .l ha hb.mark hr (hw.init u)⟩
  | cross => exact ⟨makeW .l ha.mark hb hr hw, makeW .d ha.mark hb hr hw⟩
  | push => exact ⟨makeW .l ha.one hb hr hw, makeW .p ha hb.one hr hv⟩
  | call => exact ⟨makeW .p ha hb.one hr hw, makeW .e hb.one ha hr.one hw⟩
  | ret => exact ⟨makeW .x hb.one ha hr.one hw, makeW .l ha hb.one hr hw⟩
  | revCall => exact ⟨makeW .d ha hb.one hr hw, makeW .e hb.one ha hr.mark hw⟩
  | back => exact ⟨makeW .x hb.one ha hr.mark hw, makeW .q ha hb.one hr hw⟩
  | pop => exact ⟨makeW .q ha hb.one hr hv, makeW .d ha.one hb hr hw⟩
  | restore => exact ⟨makeW .d ha hb.mark hr (hw.init u), makeW .x ha.one hb hr hw⟩

theorem testW (u : Prog) (i : Row) {w v : X → Work} (h : Wire V f)
    (hw : WorkW V w) (hv : WorkW V v) :
    Gate V (fun x => testRow u (f x) (w x) (v x) i) := by
  cases i <;> first | exact Gate.constant _ True | exact WorkW.stepW u h hw hv

theorem links_gate (u : Prog) {y z : X → CodeVec} (hs : Wire V f)
    (hy : ArrayW V y) (hz : ArrayW V z) :
    Gate V (fun x => links u (f x) (y x) (z x)) := by
  unfold links
  apply Gate.finite
  intro i
  apply Gate.bind single
  apply Gate.bind single
  apply Gate.bind single
  apply Gate.bind workBox
  apply Gate.bind workBox
  have hw := (WorkW.bound (V := extend (extend (extend V single) single) single)).fst workBox
  have hv := WorkW.bound (V := extend (extend (extend (extend V single) single) single) workBox)
  have ha := ((((Wire.bound (V := V)).fst single).fst single).fst workBox).fst workBox
  have hb := (((Wire.bound (V := extend V single)).fst single).fst workBox).fst workBox
  have hr := ((Wire.bound (V := extend (extend V single) single)).fst workBox).fst workBox
  obtain ⟨h₁,h₂⟩ := rowW u i ha hb hr hw hv
  exact (testW u i (((((hs.fst _).fst _).fst _).fst _).fst _) hw hv).and
    ((h₁.eq (((((hy.fst _).fst _).fst _).fst _).fst _)).and
      (h₂.eq (((((hz.fst _).fst _).fst _).fst _).fst _)))

end SwitchingUES.Registers
