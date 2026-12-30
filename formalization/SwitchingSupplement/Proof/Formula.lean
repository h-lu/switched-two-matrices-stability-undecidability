module

public import SwitchingSupplement.Proof.CountRoots

/-! Computable Boolean operations on rational polynomial formulas and exact ground truth. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open FeedbackProof FeedbackProof.Eff Computable

abbrev Formula := DNF RP
def Truth (v : Env) := Sat (sign v)

def atom (b : Bool) (p : RP) : Formula := [[(b,p)]]
def yes : Formula := [[]]
def no : Formula := []
def either (d e : Formula) := d ++ e
def both (d e : Formula) : Formula := d.flatMap fun c => e.map fun a => c ++ a

def conjunction (l : List Formula) := l.foldr both yes
def disjunction (l : List Formula) : Formula := l.flatten

def negateAtom (t : Bool × RP) :=
  either (atom false (opp t.2)) (atom (!t.1) t.2)
def negateClause (c : Clause RP) := disjunction (c.map negateAtom)
def negate (d : Formula) := conjunction (d.map negateClause)

variable {v : Env} {p : RP} {d e : Formula}

@[simp] theorem true_eq : Truth v (atom true p) ↔ ev v p = 0 := by
  simp [Truth,Sat,Holds,sign,atom]

@[simp] theorem true_pos : Truth v (atom false p) ↔ 0 < ev v p := by
  simp [Truth,Sat,Holds,sign,atom]

@[simp] theorem true_yes : Truth v yes := ⟨[],by simp [yes],by simp [Holds]⟩
@[simp] theorem true_no : ¬Truth v no := by simp [Truth,Sat,no]

@[simp] theorem true_either : Truth v (either d e) ↔ Truth v d ∨ Truth v e := by
  simp only [Truth,Sat,either,List.mem_append,or_and_right,exists_or]

@[simp] theorem true_both : Truth v (both d e) ↔ Truth v d ∧ Truth v e := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp z
    obtain ⟨f,g⟩ := (holds_append _ _ _).mp h
    exact ⟨⟨a,ha,f⟩,⟨b,hb,g⟩⟩
  rintro ⟨⟨a,ha,f⟩,⟨b,hb,g⟩⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,(holds_append _ _ _).mpr ⟨f,g⟩⟩

theorem true_conjunction (l : List Formula) : Truth v (conjunction l) ↔ ∀ d ∈ l, Truth v d := by
  induction l with
  | nil => simp [conjunction]
  | cons a l ih =>
    rw [show conjunction (a::l) = both a (conjunction l) from rfl,true_both,ih]
    simp

theorem true_disjunction (l : List Formula) : Truth v (disjunction l) ↔ ∃ d ∈ l, Truth v d := by
  induction l with
  | nil => simp [disjunction,Truth,Sat]
  | cons a l ih =>
    rw [show disjunction (a::l) = either a (disjunction l) from rfl,true_either,ih]
    simp

theorem true_all {α : Type} {f : α → Formula} {l : List α} :
    Truth v (conjunction (l.map f)) ↔ ∀ x ∈ l, Truth v (f x) := by simp [true_conjunction]

theorem true_some {α : Type} {f : α → Formula} {l : List α} :
    Truth v (disjunction (l.map f)) ↔ ∃ x ∈ l, Truth v (f x) := by simp [true_disjunction]

theorem true_negateAtom (t : Bool × RP) :
    Truth v (negateAtom t) ↔ ¬sign v t.2 = (if t.1 then 0 else 1) := by
  obtain ⟨_|_,p⟩ := t
  · simp [negateAtom,sign,le_iff_lt_or_eq]
  simp [negateAtom,sign]

@[simp] theorem true_negate : Truth v (negate d) ↔ ¬Truth v d := by
  simp only [negate,negateClause,true_all,true_some,true_negateAtom]
  simp only [Truth,Sat,Holds,not_exists,not_and,not_forall,exists_prop]

def ground (p : RP) : ℚ := p.foldr (fun a q => if a.2.length = 0 then a.1 + q else q) 0

theorem ev_zero (p : RP) : ev 0 p = (ground p : ℝ) := by
  induction p with
  | nil => simp [ground]
  | cons t p ih =>
    change (t.1:ℝ) * (t.2.map fun _ => (0:ℝ)).prod + ev 0 p = _
    rw [ih]
    obtain ⟨a,_|⟨b,l⟩⟩ := t <;> simp [ground]

section
variable {Z : Type} [Primcodable Z] {b : Z → Bool} {u : Z → RP} {r s : Z → Formula}
    {l : Z → List Formula}

@[fun_prop] theorem cAtom (hb : Computable b) (hu : Computable u) :
    Computable fun z => atom (b z) (u z) := by unfold atom; fun_prop
@[fun_prop] theorem cEither (hr : Computable r) (hs : Computable s) :
    Computable fun z => either (r z) (s z) := append hr hs
@[fun_prop] theorem cBoth (hr : Computable r) (hs : Computable s) :
    Computable fun z => both (r z) (s z) := by
  apply Eff.flatMap hr (g := fun z c => (s z).map fun a => c++a)
  apply Eff.map (hs.comp fst) (g := fun (t : Z × Clause RP) a => t.2++a)
  fun_prop

@[fun_prop] theorem cConjunction (h : Computable l) :
    Computable fun z => conjunction (l z) := by
  apply Eff.foldr h (const yes) (g := fun _ => both)
  fun_prop
@[fun_prop] theorem cDisjunction (h : Computable l) :
    Computable fun z => disjunction (l z) := Eff.flatten h

@[fun_prop] theorem cNegate (h : Computable r) : Computable fun z => negate (r z) := by
  apply cConjunction
  apply Eff.map h (g := fun _ => negateClause)
  apply cDisjunction
  apply Eff.map snd (g := fun (_ : Z × Clause RP) => negateAtom)
  unfold negateAtom
  exact cEither (cAtom (const false) (cOpp (snd.comp snd)))
    (cAtom (Primrec.not.to_comp.comp (fst.comp snd)) (snd.comp snd))

@[fun_prop] theorem cGround (h : Computable u) : Computable fun z => ground (u z) := by
  apply Eff.foldr h (const 0) (g := fun _ a q => if a.2.length = 0 then a.1+q else q)
  fun_prop

theorem ground_test (h : Computable r) : ComputablePred fun z => Truth 0 (r z) := by
  have t : ComputablePred fun a : Bool × RP =>
      sign 0 a.2 = if a.1 then 0 else 1 := by
    have c : Computable fun a : Bool × RP => ground a.2 := cGround snd
    have b : ComputablePred fun a : Bool × RP => a.1 = true := Eff.eq fst (const true)
    refine (Eff.or (Eff.and b (Eff.eq c (const 0)))
      (Eff.and b.not (qLt (const 0) c))).of_eq ?_
    rintro ⟨_|_,p⟩ <;> simp [sign,ev_zero]
  have m : ComputablePred fun c : Clause RP => Holds (sign 0) c :=
    all_mem Computable.id (r := fun (_ : Clause RP) (a : Bool × RP) => sign 0 a.2 = if a.1 then 0 else 1) (pull t snd)
  exact ex_mem h (r := fun _ => Holds (sign 0)) (pull m snd)

end

end SwitchingUES.Supplement.QE
