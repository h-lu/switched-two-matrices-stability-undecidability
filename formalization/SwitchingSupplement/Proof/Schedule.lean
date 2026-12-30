module

public import SwitchingSupplement.Proof.Commands

/-! A total computable instruction schedule. Each ticket is visited and each command consumes one invocation of a fixed interpreter. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers FeedbackProof FeedbackProof.Eff Computable

def selectItem {A : Type} [Primcodable A] [Inhabited A] (j : ℕ) : A :=
  (Encodable.decode j).getD default

theorem select_at {A : Type} [Primcodable A] [Inhabited A] (u : A) :
    selectItem (Encodable.encode u) = u := by simp [selectItem]

theorem cSelect {A : Type} [Primcodable A] [Inhabited A] :
    Computable (selectItem (A := A)) := option_getD Computable.decode (const _)

def ticket : ℕ → Trial := selectItem

theorem select_onto {A : Type} [Primcodable A] [Inhabited A] : Function.Surjective (selectItem (A := A)) :=
  fun x => ⟨_,select_at x⟩

theorem ticket_at : Function.Surjective ticket := select_onto (A := Trial)

theorem cticket : Computable ticket := cSelect (A := Trial)

def tail (d j : ℕ) : List Cmd := by
  classical
  exact if Legal d (ticket j) then execute (ticket j).2 ++ [finish] else []

def block (d j : ℕ) := clear :: tail d j

theorem across {d : ℕ} {s : Point (d+1)} (hs : s ∈ cube (d+1))
    (h : s ∈ universalClosed d) (j : ℕ) (x : I) : ∃ y, Seq s (block d j) x y := by
  classical
  unfold block tail
  split
  · next a => exact (correct hs h a).run x
  exact ⟨_,_,clear_eq.mpr rfl,rfl⟩

theorem blocked {d : ℕ} {s : Point (d+1)} (hs : s ∈ cube (d+1))
    (h : s ∉ universalClosed d) : ∃ j, ∀ x y, ¬Seq s (block d j) x y := by
  obtain ⟨u,hu,he⟩ := violation hs h
  obtain ⟨j,rfl⟩ := ticket_at u
  refine ⟨j,?_⟩
  unfold block tail
  rw [ite_eq_left hu]
  exact he.stuck

theorem cLoad : Computable load :=
  Primrec.option_some.to_comp.comp (Primrec.option_some.to_comp.comp
    ((const false).pair Computable.id))

theorem cTest : Computable test :=
  Primrec.option_some.to_comp.comp (Primrec.option_some.to_comp.comp
    ((const true).pair Computable.id))

theorem cOne : Computable tryOne :=
  append (Eff.map (rev snd) (g := fun _ => load) (cLoad.comp snd))
    (Eff.cons (cTest.comp (fst.comp (snd.comp fst))) (const []))

theorem cExecute : Computable execute := by
  have c := Eff.flatten (Eff.map (Computable.id (α := List Test)) (g := fun _ => tryOne)
    (cOne.comp snd))
  unfold execute
  exact c.of_eq fun _ => List.flatMap_def.symm

theorem cReindex {A : Type} [Primcodable A] {P : ℕ × A → Prop} {f : ℕ → A}
    (p : ComputablePred P) (a : Computable f) : ComputablePred fun z : ℕ × ℕ =>
      P (z.1, f z.2) := pull p (fst.pair (a.comp snd))

attribute [local irreducible] tail Legal ticket

theorem test_ticket : ComputablePred (fun z : ℕ × ℕ => Legal z.1 (ticket z.2)) :=
  cReindex (A := Trial) (P := fun z => Legal z.1 z.2) (f := ticket) cLegal cticket

theorem cTail : Computable (fun z : ℕ × ℕ => tail z.1 z.2) := by
  classical
  unfold tail
  exact Eff.choose test_ticket (append (cExecute.comp (snd.comp (cticket.comp snd)))
    (const [finish])) (const [])

abbrev Page := ℕ × ℕ × List Cmd

def fetch (z : Page) : Cmd × Page :=
  if z.2.2 = [] then (clear,z.1,z.2.1+1,tail z.1 z.2.1)
  else (z.2.2.head?.getD clear,z.1,z.2.1,z.2.2.tail)

theorem cFetch : Computable fetch := by
  unfold fetch
  apply Eff.choose
  · fun_prop
  · apply Computable.pair (const _)
    apply Computable.pair fst
    apply Computable.pair (natAdd (fst.comp snd) (const 1))
    refine cTail.comp (g := fun z : Page => (z.1,z.2.1)) ?_
    fun_prop
  · apply Computable.pair
    · exact option_getD (Primrec.list_head?.to_comp.comp (snd.comp snd)) (const clear)
    apply Computable.pair fst
    apply Computable.pair (fst.comp snd)
    exact Primrec.list_tail.to_comp.comp (snd.comp snd)

def number (z : Page) := 2 * Encodable.encode z + 3

theorem number_pos (z : Page) : 0 < number z := by unfold number; omega

theorem ceiling_ex (n : ℕ) : ∃ k : ℕ, n ≤ 2^k :=
  ⟨n,(Nat.lt_two_pow_self (n := n)).le⟩

def decode (n : ℕ) : Page :=
  if n % 2 = 1 ∧ 1 < n then (Encodable.decode ((n-3)/2)).getD default
  else (Nat.find (ceiling_ex n),0,[])

theorem decode_number (z : Page) : decode (number z) = z := by
  rw [decode,ite_eq_left (by unfold number; omega),
    show (number z-3)/2 = Encodable.encode z by unfold number; omega]
  simp

theorem decode_start (d : ℕ) : decode (2^d) = (d,0,[]) := by
  have hn : ¬ ((2:ℕ)^d % 2 = 1 ∧ 1 < 2^d) := by
    cases d
    · simp
    rw [pow_succ]; omega
  rw [decode,ite_eq_right hn]
  have e := Nat.find_spec (ceiling_ex (2^d))
  have h := Nat.find_min' (ceiling_ex (2^d)) (le_refl (2^d))
  rw [le_antisymm h ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp e)]

theorem cDecode : Computable decode := by
  have c := Computable.find (P := fun n k : ℕ => n ≤ 2^k)
    ((natLt (natPow (const 2) (snd (α := ℕ))) fst).not.of_eq (fun _ => not_lt)) ceiling_ex
  have v : Computable (fun n : ℕ => (n-3)/2) :=
    Primrec.nat_div.to_comp.comp (natSub Computable.id (const 3)) (const 2)
  exact Eff.choose (Eff.and (Eff.eq (natMod Computable.id (const 2)) (const 1))
    (natLt (const 1) Computable.id)) (option_getD (Computable.decode.comp v) (const default))
      (c.pair (const (0,[])))

def issueCmd (n : ℕ) := ((fetch (decode n)).1,number (fetch (decode n)).2)

theorem compiled : Computable issueCmd :=
  let c := cFetch.comp cDecode
  (fst.comp c).pair (natAdd (natMul (const 2) (Computable.encode.comp (snd.comp c))) (const 3))

theorem issue_pos (n : ℕ) : 0 < (issueCmd n).2 := number_pos _

end SwitchingUES.Supplement.Scanner
