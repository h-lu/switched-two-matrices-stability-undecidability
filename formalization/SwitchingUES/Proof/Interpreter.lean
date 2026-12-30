module

public import SwitchingUES.Proof.Compiler
public import SwitchingUES.Proof.Reuse.Stages
public import Mathlib.Computability.TuringMachine.ToPartrec

/-! One fixed finitely supported TM2 program. Its input is the binary word for 2^e, built one bit per comparison. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


open FeedbackProof.Eff Computable

def printed (x : ℕ) : Prop :=
  ∃ e, 2^e = x ∧ ∃ j k, 0 ∈ Code.evaln k (Code.ofNatCode e) j

theorem printed_re : REPred printed := by
  have c : Computable (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      Code.evaln x.2 (Code.ofNatCode x.1.1.2) x.1.2) := by
    rw [← Code.ofNatCode_eq]
    exact Code.primrec_evaln.to_comp.comp
      ((snd.pair ((Computable.ofNat Code).comp (snd.comp (fst.comp fst)))).pair (snd.comp fst))
  have r : REPred (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      0 ∈ Code.evaln x.2 (Code.ofNatCode x.1.1.2) x.1.2) :=
    (FeedbackProof.Eff.eq c (const (some 0))).to_re
  have k : ComputablePred (fun x : ℕ × ℕ => 2 ^ x.2 = x.1) := by fun_prop
  exact re_exists (re_inter k.to_re (re_exists (re_exists r)))

theorem printed_pow (p : Code × ℕ) :
    printed (2^(boxProgram p).encodeCode) ↔ (p.1.eval p.2).Dom := by
  constructor
  · rintro ⟨e, he, h⟩
    have e' : e = (boxProgram p).encodeCode :=
      pow_right_injective₀ (a := (2:ℕ)) (by decide) (by decide) he
    subst e
    exact ((enumerateBox p 0).1 h).1
  · exact fun h => ⟨_, rfl, (enumerateBox p 0).2 ⟨h, rfl⟩⟩

theorem interpreter :
    ∃ u : ToPartrec.Code, ∀ x : ℕ,
      (StateTransition.eval (TM2.step tr) (init u [x])).Dom ↔ printed x := by
  obtain ⟨c, hc⟩ := ceSource printed printed_re
  let f (v : List.Vector ℕ 1) := c.eval (v.get 0)
  have hf : Partrec f :=
    Code.eval_part.comp (const _) (vector_get.comp Computable.id (const _))
  obtain ⟨u,hu⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part hf)
  refine ⟨u, fun x => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[x], rfl⟩
  rw [tr_eval, hu v]
  exact (hc x).symm

private theorem pow_posnum (e : ℕ) : ∃ p : PosNum, (p : ℕ) = 2^e := by
  induction e with
  | zero => exact ⟨.one, rfl⟩
  | succ e ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p.bit0, by rw [PosNum.cast_bit0, hp, pow_succ, mul_two]⟩

theorem input_succ (e : ℕ) :
    trList [2^(e+1)] = Γ'.bit0 :: trList [2^e] := by
  obtain ⟨p, hp⟩ := pow_posnum e
  have h₁ : ((Num.pos p : Num) : ℕ) = 2^e := hp
  have h₂ : ((Num.pos p.bit0 : Num) : ℕ) = 2^(e+1) := by
    change (p.bit0 : ℕ) = _
    rw [PosNum.cast_bit0, hp, pow_succ, mul_two]
  rw [trList.eq_2, trList.eq_2, trNat, trNat, ← h₂, ← h₁, Num.of_to_nat, Num.of_to_nat]
  rfl

instance keys : Fintype K' :=
  Fintype.ofList [.main, .rev, .aux, .stack] (by intro i; cases i <;> simp)

abbrev Prog := ToPartrec.Code

def support (u : Prog) := codeSupp u Cont'.halt

abbrev Label (u : Prog) := ↥(support u)

def initial (u : Prog) : Label u :=
  ⟨trNormal u .halt, (tr_supports u .halt).1⟩

end SwitchingUES.Registers
