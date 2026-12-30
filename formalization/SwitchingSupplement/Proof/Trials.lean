module

public import SwitchingSupplement.Proof.Comparisons

/-! Finite streams of addressed comparisons, with exact soundness and exhaustion of all failures. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers FeedbackProof FeedbackProof.Eff Computable

abbrev Trial := Ticket × List Test

def Legal (d : ℕ) (u : Trial) :=
  u.2.map Prod.fst = issue d u.1 ∧ ∀ z ∈ u.2, Works z

variable {d : ℕ} {s : Point (d+1)}

def Good (s : Point (d+1)) (l : List Test) :=
  ∃ t ∈ l, ∀ x, Guard s t.1.2.1 (loadBits t.2 x)

def Bad (s : Point (d+1)) (l : List Test) :=
  ∀ t ∈ l, ∀ x, ¬Guard s t.1.2.1 (loadBits t.2 x)

theorem correct (hs : s ∈ cube (d+1)) (h : s ∈ universalClosed d)
    {u : Trial} (hu : Legal d u) : Good s u.2 := by
  obtain ⟨a,ha,b⟩ := (issued hs).mpr h u.1
  rw [← hu.1] at ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  exact ⟨t,ht,guaranteed b (hu.2 _ ht)⟩

theorem in_range (d : ℕ) (z : Ticket) : ∀ a ∈ issue d z, a.1 < d+1 := by
  obtain ⟨m,e,k,j,l⟩ := z
  have b : ∀ a ∈ shield e, a.1 < d+1 := by
    intro a
    by_cases h : e = 0 <;> simp [shield,h] <;> rintro (rfl|rfl) <;> exact Nat.zero_le _
  have g : ∀ a ∈ gap m, a.1 < d+1 := by
    intro a
    by_cases h : m = 0 <;> simp [gap,h] <;> rintro (rfl|rfl) <;> exact Nat.zero_le _
  simp only [issue]
  split
  · exact b
  split
  · intro a ha
    rcases List.mem_append.mp ha with u|u
    · exact b _ u
    rw [exclude,tab_ofFn,List.mem_flatten] at u
    obtain ⟨_,ht,ha⟩ := u
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact i.isLt
  exact g

theorem violation (hs : s ∈ cube (d+1)) (h : s ∉ universalClosed d) :
    ∃ u, Legal d u ∧ Bad s u.2 := by
  obtain ⟨z,hz⟩ := not_forall.mp (mt (issued hs).mp h)
  have aux (l : List Atom) (hn : ¬Pass s l) (hr : ∀ a ∈ l, a.1 < d+1) :
      ∃ m : List Test, m.map Prod.fst = l ∧ (∀ t ∈ m, Works t) ∧ Bad s m := by
    induction l with
    | nil => exact ⟨[],rfl,by simp,by simp [Bad]⟩
    | cons a l ih =>
      rw [pass_cons,not_or] at hn
      obtain ⟨m,rfl,hw,hb⟩ := ih hn.2 fun _ u => hr _ (.tail _ u)
      obtain ⟨w,u,v⟩ := failed hn.1 (i := ⟨_,hr a (.head _)⟩) rfl hs
      refine ⟨(a,w)::m,rfl,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro u hw
      simpa only [Bad,List.forall_mem_cons] using And.intro v hb
  obtain ⟨l,e,a,b⟩ := aux _ hz (in_range d z)
  exact ⟨(z,l),⟨e,a⟩,b⟩

theorem cEndpoint {X : Type} [Primcodable X] {w : X → List Bool} (h : Computable w) (x : ℚ) :
    Computable fun z => endpoint (w z) x :=
  Eff.foldr h (const x) (g := fun _ (b : Bool) (q : ℚ) => ((if b then 1 else 0)+q)/2)
    (qDiv (qAdd (Eff.choose (of_bool (fst.comp snd)) (const 1) (const 0))
      (snd.comp snd)) (const 2))

theorem cWorks : ComputablePred Works := by
  let w : Computable (fun z : Test => width z.1.1) := qDiv (const 1) (qPow (const 2) (fst.comp fst))
  have l : Computable (fun z : Test => limit z.1.1 z.1.2.2) :=
    qDiv (qMul (qAdd (const 12) (qMul (const 2) (snd.comp (snd.comp fst)))) w) (const 16)
  have b : ComputablePred (fun z : Test => z.1.2.1 = true) := of_bool (fst.comp (snd.comp fst))
  have a : Computable (fun z : Test => endpoint z.2 0) := cEndpoint snd 0
  have c : Computable (fun z : Test => endpoint z.2 1) := cEndpoint snd 1
  refine Eff.and (qLe (qDiv (qMul (const 11) w) (const 16)) a)
    (Eff.and (qLe c (qDiv (qMul (const 15) w) (const 16))) ?_)
  exact ((Eff.and (Eff.impl b (qLe c l)) (Eff.impl b.not (qLe l a))).of_eq
    fun z => by cases z.1.2.1 <;> simp)

theorem certifies {X : Type} [Primcodable X] {l : X → List Test} {u : X → List Atom}
    (hl : Computable l) (h : Computable u) :
    ComputablePred (fun z => (l z).map Prod.fst = u z ∧ ∀ a ∈ l z, Works a) :=
  Eff.and (Eff.eq (Eff.map hl (g := fun _ t => t.1) (fst.comp snd)) h)
    (all_mem hl (r := fun _ t => Works t) (pull cWorks snd))

theorem cLegal : ComputablePred (fun z : ℕ × Trial => Legal z.1 z.2) := by
  refine certifies (X := ℕ × Trial) (l := fun z => z.2.2) (u := fun z => issue z.1 z.2.1)
    ?_ ?_
  · fun_prop
  refine cAssemble (X := ℕ × Trial) (d := Prod.fst) (m := fun x => x.2.1.1)
    (e := fun x => x.2.1.2.1) (k := fun x => x.2.1.2.2.1) (j := fun x => x.2.1.2.2.2.1)
    (l := fun x => x.2.1.2.2.2.2) ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop

end SwitchingUES.Supplement.Scanner
