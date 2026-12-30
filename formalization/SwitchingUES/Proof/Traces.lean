module

public import SwitchingUES.Proof.StackOps

/-! Finite case splits for the *whole* statement at each supported TM2 label. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


abbrev Instr := TM2.Stmt (fun _ : K' => Γ') Λ' Store
abbrev Config := TM2.Cfg (fun _ : K' => Γ') Λ' Store
abbrev StateCode := Option Λ' × Store

structure Branch where
  ops : List Op
  out : StateCode
  deriving DecidableEq

def prependOp (a : Op) (b : Branch) := { b with ops := a :: b.ops }

def traces : Instr → Store → Finset Branch
  | .push k f q, s => (traces q s).image (prependOp (.push k (f s)))
  | .peek k f q, s => Finset.univ.biUnion fun a =>
      (traces q (f s a)).image (prependOp (.read k false a))
  | .pop k f q, s => Finset.univ.biUnion fun a =>
      (traces q (f s a)).image (prependOp (.read k true a))
  | .load f q, s => traces q (f s)
  | .branch f q p, s => cond (f s) (traces q s) (traces p s)
  | .goto f, s => {⟨[], some (f s), s⟩}
  | .halt, s => {⟨[], none, s⟩}

def realizes (B : Finset Branch) (x y : Data) (z : StateCode) :=
  ∃ b ∈ B, Exec b.ops x y ∧ b.out = z

theorem realizes_cons (a : Op) (B : Finset Branch) (x y : Data) (z : StateCode) :
    realizes (B.image (prependOp a)) x y z ↔
    ∃ u, a.act x u ∧ realizes B u y z := by
  constructor
  · rintro ⟨b,hb,he,hz⟩
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨u, hu, hv⟩ := he
    exact ⟨u, hu, c, hc, hv, hz⟩
  · rintro ⟨u, hu, c, hc, hv, hz⟩
    exact ⟨_, Finset.mem_image_of_mem _ hc, ⟨u,hu,hv⟩, hz⟩

theorem realizes_read (p : Bool) (k : K') (B : Store → Finset Branch)
    (l : Tape) (t y : Data) (z : StateCode) :
    realizes (Finset.univ.biUnion fun a => (B a).image (prependOp (.read k p a)))
      (pack l t) y z ↔ realizes (B (l k).head?) (pack (afterRead k p l) t) y z := by
  constructor
  · rintro ⟨b,hb,he,hz⟩
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨u,hu,h⟩ := (realizes_cons _ _ _ _ _).mp ⟨b,ha,he,hz⟩
    obtain ⟨rfl,rfl⟩ := (read_spec _ _ _ _ _ _).mp hu
    exact h
  · intro h
    obtain ⟨b,hb,h'⟩ := (realizes_cons (.read k p (l k).head?)
      (B (l k).head?) (pack l t) y z).mpr
        ⟨_, (read_spec _ _ _ _ _ _).2 ⟨rfl,rfl⟩, h⟩
    exact ⟨b,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hb⟩,h'⟩

def configCode (c : Config) : StateCode := (c.l, c.var)

theorem traces_spec (q : Instr) (s : Store) (l : Tape) (t y : Data) (z : StateCode) :
    realizes (traces q s) (pack l t) y z ↔
    y = pack (TM2.stepAux q s l).stk t ∧ configCode (TM2.stepAux q s l) = z := by
  induction q generalizing s l with
  | push k f q ih =>
    rw [traces, realizes_cons]
    simp only [push_spec, exists_eq_left, ih, TM2.stepAux]
  | peek k f q ih =>
    rw [traces, realizes_read false k (fun a => traces q (f s a))]
    exact ih _ _
  | pop k f q ih =>
    rw [traces, realizes_read true k (fun a => traces q (f s a))]
    exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q p hq hp =>
    rw [traces, TM2.stepAux]
    cases f s
    · exact hp _ _
    · exact hq _ _
  | goto f => simp [traces, realizes, Exec, configCode]
  | halt => simp [traces, realizes, Exec, configCode]

end SwitchingUES.Registers
