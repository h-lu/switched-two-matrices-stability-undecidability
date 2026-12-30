module

public import SwitchingUES.Proof.Endless
public import Mathlib.Tactic.Linarith

/-! Separated closed digit intervals and arbitrary unread tails. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}


abbrev I := Set.Icc (0 : ℝ) 1

def digits : Digits I where
  one u := ⟨u.val / 4, by constructor <;> linarith [u.property.1,u.property.2]⟩
  mark u := ⟨(3 + u.val) / 4, by constructor <;> linarith [u.property.1,u.property.2]⟩
  one_inj := by
    intro u v e
    apply Subtype.ext
    have h : u.val / 4 = v.val / 4 := congrArg Subtype.val e
    linarith
  mark_inj := by
    intro u v e
    apply Subtype.ext
    have h : (3 + u.val) / 4 = (3 + v.val) / 4 := congrArg Subtype.val e
    linarith
  sep := by
    intro u v e
    have h : u.val / 4 = (3 + v.val) / 4 := congrArg Subtype.val e
    linarith [u.property.2,v.property.1]

def bottom : I := ⟨0, le_rfl, zero_le_one⟩

theorem ones : digits.one bottom = bottom := Subtype.ext (zero_div _)

variable {α : Type} [Fintype α]
def number (a : α) := ((Fintype.equivFin α) a).val

theorem number_inj : Function.Injective (number (α := α)) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

def stamp (a : α) (u : I) : I :=
  ⟨(2 * (number a : ℝ) + u.val) / (2 * Fintype.card α + 1), by
    have h : (number a : ℝ) < Fintype.card α := by
      exact_mod_cast ((Fintype.equivFin α) a).isLt
    exact ⟨div_nonneg (by linarith [u.property.1]) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [u.property.2])⟩⟩

theorem stamp_eq {a b : α} {u v : I} :
    stamp a u = stamp b v ↔ a = b ∧ u = v := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have he : 2 * (number a : ℝ) + u.val = 2 * (number b : ℝ) + v.val :=
    (div_left_inj₀ (by positivity : (2 * (Fintype.card α : ℝ) + 1) ≠ 0)).mp
      (congrArg Subtype.val h)
  have hn : number a = number b := by
    have h₁ : (number a : ℝ) < number b + 1 := by linarith [u.property.1, v.property.2]
    have h₂ : (number b : ℝ) < number a + 1 := by linarith [u.property.2, v.property.1]
    exact le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₁))
      (Nat.le_of_lt_succ (by exact_mod_cast h₂))
  rw [hn] at he
  exact ⟨number_inj hn, Subtype.ext (add_left_cancel he)⟩

theorem stamp_inj (a : α) : Function.Injective (stamp a) :=
  fun _ _ h => (stamp_eq.mp h).2

end SwitchingUES.Registers
