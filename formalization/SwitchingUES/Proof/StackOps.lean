module

public import SwitchingUES.Proof.Interpreter
public import SwitchingUES.Proof.Stamp

/-! Stack operations on the full cube. A specified pop is injective and preserves the bottom marker when reading the empty list. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


abbrev Store := Option Γ'
abbrev Tape := K' → List Γ'
abbrev Data := K' → I

def word : List Γ' → I → I
  | [], t => stamp (none : Store) t
  | a::l, t => stamp (some a) (word l t)

theorem word_inj (l : List Γ') : Function.Injective (word l) := by
  induction l with
  | nil => exact stamp_inj _
  | cons _ _ ih => exact (stamp_inj _).comp ih

def pack (l : Tape) (t : Data) : Data := fun k => word (l k) (t k)

theorem pack_inj (l : Tape) : Function.Injective (pack l) :=
  fun _ _ h => funext fun k => word_inj (l k) (congrFun h k)

open Function

theorem pack_update (l : Tape) (t : Data) (k : K') (u : List Γ') :
    pack (update l k u) t = update (pack l t) k (word u (t k)) := by
  funext j
  by_cases hj : j = k
  · simp [hj,pack]
  · simp [pack,hj]

inductive Op
| push : K' → Γ' → Op
| read : K' → Bool → Store → Op
deriving DecidableEq

def Op.act : Op → Data → Data → Prop
  | .push k a, x, y => y = update x k (stamp (some a) (x k))
  | .read k p a, x, y => ∃ t, x k = stamp a t ∧
      y = if p && a.isSome then update x k t else x

def Exec : List Op → Data → Data → Prop
  | [], x, y => y = x
  | a::l, x, y => ∃ z, a.act x z ∧ Exec l z y

theorem Op.undo {o : Op} {x y z : Data} (hx : o.act x z) (hy : o.act y z) :
    x = y := by
  cases o with
  | push k a =>
    rw [Op.act] at hx hy
    have e := hx.symm.trans hy
    funext j
    by_cases hj : j = k
    · subst j
      apply stamp_inj (some a)
      simpa using congrFun e k
    · simpa [hj] using congrFun e j
  | read k p a =>
    obtain ⟨u,hu,he⟩ := hx
    obtain ⟨v,hv,hf⟩ := hy
    have e := he.symm.trans hf
    split at e
    · funext j
      by_cases hj : j = k
      · have huv : u = v := by simpa using congrFun e k
        rw [hj, hu, hv, huv]
      · simpa [hj] using congrFun e j
    · exact e

theorem Exec.undo {l : List Op} {x y z : Data} (hx : Exec l x z) (hy : Exec l y z) :
    x = y := by
  induction l generalizing x y with
  | nil => exact (Eq.symm hx).trans hy
  | cons a l ih =>
    obtain ⟨u, hu, h₁⟩ := hx
    obtain ⟨v, hv, h₂⟩ := hy
    have huv := ih h₁ h₂
    subst v
    exact Op.undo (o := a) hu hv

theorem push_spec (k : K') (a : Γ') (l : Tape) (t y : Data) :
    (Op.push k a).act (pack l t) y ↔ y = pack (update l k (a :: l k)) t := by
  rw [Op.act,pack_update]
  rfl

def afterRead (k : K') (p : Bool) (l : Tape) : Tape :=
  if p then update l k (l k).tail else l

theorem read_spec (k : K') (p : Bool) (a : Store) (l : Tape) (t y : Data) :
    (Op.read k p a).act (pack l t) y ↔
    a = (l k).head? ∧ y = pack (afterRead k p l) t := by
  rw [Op.act]
  change (∃ z, word (l k) (t k) = stamp a z ∧ _) ↔ _
  unfold afterRead
  cases p <;> cases e : l k with
  | nil =>
    simp only [word, stamp_eq, List.head?_nil, List.tail_nil, Bool.false_eq_true,
      ite_false, ite_true, Bool.and_eq_true]
    constructor
    · rintro ⟨z, ⟨rfl, rfl⟩, rfl⟩
      simp [← e]
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, ⟨rfl,rfl⟩, by simp [← e]⟩
  | cons b m =>
    simp only [word, stamp_eq, List.head?_cons, Bool.false_eq_true, ite_false, ite_true,
      List.tail_cons, Bool.and_eq_true]
    constructor
    · rintro ⟨z, ⟨rfl, rfl⟩, rfl⟩
      simp [pack_update]
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, ⟨rfl,rfl⟩, by simp [pack_update]⟩

end SwitchingUES.Registers
