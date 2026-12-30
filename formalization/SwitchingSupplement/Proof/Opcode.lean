module

public import SwitchingSupplement.Proof.Schedule

/-! An actual TM2 returning an opcode ahead of its next positive input, least-significant bit first. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers FeedbackProof FeedbackProof.Eff Computable Turing PartrecToTM2

def opcode : Cmd → Bool × Bool × Bool
  | none => (false,false,false)
  | some none => (false,false,true)
  | some (some (a,b)) => (true,a,b)

theorem opcode_inj : Function.Injective opcode := by
  rintro (_|_|⟨a,b⟩) (_|_|⟨u,v⟩) <;> simp [opcode]

theorem finite_comp {A Y : Type} [Fintype A] [Primcodable A] [Primcodable Y]
    [Nonempty Y] (f : A → Y) : Computable f := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  have aux (s : Finset A) : Computable fun i => if i ∈ s then f i else y := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (α := A) y)
    | @insert a s _ ih =>
      refine (Eff.choose (Eff.eq Computable.id (const a)) (const (f a)) ih).of_eq fun b => ?_
      by_cases h : b = a <;> simp [h]
  simpa using aux .univ

def push (b : Bool) (n : ℕ) := n+n+if b then 1 else 0
def send (c : Cmd) (n : ℕ) :=
  push (opcode c).1 (push (opcode c).2.1 (push (opcode c).2.2 n))

theorem push_pos (b : Bool) {n : ℕ} (h : 0 < n) : 0 < push b n := by unfold push; omega

theorem cPush {X : Type} [Primcodable X] {b : X → Bool} {n : X → ℕ}
    (hb : Computable b) (hn : Computable n) : Computable fun x => push (b x) (n x) :=
  natAdd (natAdd hn hn) (Eff.choose (of_bool hb) (const _) (const _))

def result (n : ℕ) := send (issueCmd n).1 (issueCmd n).2

theorem cResult : Computable result :=
  let c := (finite_comp opcode).comp (fst.comp compiled)
  cPush (fst.comp c) (cPush (fst.comp (snd.comp c))
    (cPush (snd.comp (snd.comp c)) (snd.comp compiled)))

def symbol (b : Bool) := if b then Γ'.bit1 else Γ'.bit0

theorem tr_push (b : Bool) {m : ℕ} (h : 0 < m) :
    trList [push b m] = symbol b :: trList [m] := by
  have aux : ∃ p : PosNum, (p : ℕ) = m := by
    have e := Num.to_of_nat m
    generalize (m:Num) = n at e
    cases n with
    | zero => exact (h.ne' (show 0 = m from e).symm).elim
    | pos p => exact ⟨p,e⟩
  obtain ⟨p,rfl⟩ := aux
  have hz : push false (p:ℕ) = (p.bit0:ℕ) := by simp [push,PosNum.cast_bit0]
  have ho : push true (p:ℕ) = (p.bit1:ℕ) := by simp [push,PosNum.cast_bit1]
  rw [trList.eq_2,trList.eq_2,trNat,trNat,PosNum.of_to_nat]
  cases b
  · rw [hz,PosNum.of_to_nat]; rfl
  · rw [ho,PosNum.of_to_nat]; rfl

def header (c : Cmd) (x : I) :=
  stamp (some (symbol (opcode c).1)) (stamp (some (symbol (opcode c).2.1))
    (stamp (some (symbol (opcode c).2.2)) x))

theorem symbol_inj : Function.Injective symbol := by
  rintro (_|_) (_|_) <;> simp [symbol]

theorem header_inj {c e : Cmd} {x y : I} (h : header c x = header e y) :
    c = e ∧ x = y := by
  obtain ⟨a,h⟩ := stamp_eq.mp h
  obtain ⟨b,h⟩ := stamp_eq.mp h
  obtain ⟨k,h⟩ := stamp_eq.mp h
  exact ⟨opcode_inj (Prod.ext (symbol_inj (Option.some.inj a))
    (Prod.ext (symbol_inj (Option.some.inj b)) (symbol_inj (Option.some.inj k)))),h⟩

def write (c : Cmd) (u : Data) : Data := Function.update u .main (header c (u .main))

theorem write_inj {c e : Cmd} {u v : Data} (h : write c u = write e v) :
    c = e ∧ u = v := by
  have m := congrFun h .main
  simp only [write,Function.update_self] at m
  refine ⟨(header_inj m).1, funext fun i => ?_⟩
  by_cases hi : i = .main
  · subst i; exact (header_inj m).2
  simpa only [write,Function.update_of_ne hi] using congrFun h i

def memory (n : ℕ) : Tape := K'.elim (trList [n]) [] [] []

theorem encoded (n : ℕ) (t : Data) :
    pack (memory (result n)) t = write (issueCmd n).1 (pack (memory (issueCmd n).2) t) := by
  funext i
  cases i
  · rw [write,Function.update_self]
    change word (trList [result n]) _ = header _ (word (trList [_]) _)
    rw [result,send,tr_push _ (push_pos _ (push_pos _ (issue_pos n))),
      tr_push _ (push_pos _ (issue_pos n)),tr_push _ (issue_pos n)]
    rfl
  all_goals rfl

def Computes (u : Prog) :=
  ∀ n, StateTransition.Reaches (TM2.step tr) (init u [n]) (halt [result n])

theorem compute : ∃ u, Computes u := by
  let f (v : List.Vector ℕ 1) : Part ℕ := Part.some (result (v.get 0))
  have hf : Partrec f := cResult.comp (vector_get.comp Computable.id (const _))
  obtain ⟨u,hu⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part hf)
  refine ⟨u,fun n => ?_⟩
  suffices halt [result n] ∈ StateTransition.eval (TM2.step tr) (init u [n]) from
    (StateTransition.mem_eval.mp this).1
  let v : List.Vector ℕ 1 := ⟨[n],rfl⟩
  rw [tr_eval,hu v]
  simp [f,v]
  exact Part.mem_some (halt [result n])

end SwitchingUES.Supplement.Scanner
