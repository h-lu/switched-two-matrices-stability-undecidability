/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/FractionOps.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies and retained the needed computational rules. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.Effective

/-!
# Exact rational arithmetic and search over the represented field

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
variable {X Y Z W : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]
  {p q : X → Prop} {f : X → Y} {u v : X → ℕ}

@[fun_prop] theorem cpos : Computable pos := prim_pos.to_comp
@[fun_prop] theorem cneg : Computable neg := prim_neg.to_comp
@[fun_prop] theorem cden : Computable den := prim_den.to_comp

def frac (a b d : ℕ) := rat (Nat.pair (Nat.pair a b) (d-1))

theorem frac_eq (a b : ℕ) (h : 0 < d) : frac a b d = ((a:ℚ)-b)/d := by
  simp [frac,rat_eq,pos,neg,den,Nat.sub_add_cancel h]

@[fun_prop] theorem cfrac {w : X → ℕ} (hu : Computable u) (hv : Computable v) (hw : Computable w) :
    Computable fun x => frac (u x) (v x) (w x) := by unfold frac; fun_prop

variable {a b : X → ℚ}

@[fun_prop] theorem qNat (hu : Computable u) : Computable fun x => (u x : ℚ) :=
  (cfrac hu (const 0) (const 1)).of_eq (by simp [frac_eq _ _ zero_lt_one])

@[fun_prop] theorem qLt (ha : Computable a) (hb : Computable b) :
    ComputablePred fun x => a x < b x :=
  (pull prim_lt.computablePred ((comp_pack.comp ha).pair (comp_pack.comp hb))).of_eq
    fun x => by simp [pack_spec]

@[fun_prop] theorem qLe (ha : Computable a) (hb : Computable b) :
    ComputablePred fun x => a x ≤ b x := (qLt hb ha).not.of_eq fun _ => not_lt

@[fun_prop] theorem qGe (ha : Computable a) (hb : Computable b) :
    ComputablePred fun x => a x ≥ b x := qLe hb ha

@[fun_prop] theorem qGt (ha : Computable a) (hb : Computable b) :
    ComputablePred fun x => a x > b x := qLt hb ha

theorem unpack (a : ℚ) : ((pos (pack a):ℚ) - neg (pack a)) / den (pack a) = a :=
  (rat_eq _).symm.trans (pack_spec a)

@[fun_prop] theorem qAdd (ha : Computable a) (hb : Computable b) :
    Computable fun x => a x + b x := by
  have z : Computable fun x => frac
      (pos (pack (a x)) * den (pack (b x)) + pos (pack (b x)) * den (pack (a x)))
      (neg (pack (a x)) * den (pack (b x)) + neg (pack (b x)) * den (pack (a x)))
      (den (pack (a x)) * den (pack (b x))) := by fun_prop
  refine z.of_eq fun x => ?_
  rw [frac_eq _ _ (Nat.mul_pos (den_pos _) (den_pos _))]
  have pa := den_pos (pack (a x))
  have pb := den_pos (pack (b x))
  conv_rhs => rw [← unpack (a x),← unpack (b x)]
  push_cast
  field_simp
  ring

@[fun_prop] theorem qMul (ha : Computable a) (hb : Computable b) :
    Computable fun x => a x * b x := by
  have z : Computable fun x => frac
      (pos (pack (a x)) * pos (pack (b x)) + neg (pack (a x)) * neg (pack (b x)))
      (neg (pack (a x)) * pos (pack (b x)) + neg (pack (b x)) * pos (pack (a x)))
      (den (pack (a x)) * den (pack (b x))) := by fun_prop
  refine z.of_eq fun x => ?_
  rw [frac_eq _ _ (Nat.mul_pos (den_pos _) (den_pos _))]
  conv_rhs => rw [← unpack (a x),← unpack (b x)]
  push_cast
  rw [div_mul_div_comm]
  ring

@[fun_prop] theorem qNeg (ha : Computable a) : Computable fun x => -a x :=
  (qMul (const (-1)) ha).of_eq (by simp)

@[fun_prop] theorem qSub (ha : Computable a) (hb : Computable b) :
    Computable fun x => a x - b x := by simp only [sub_eq_add_neg]; fun_prop

@[fun_prop] theorem qAbs (ha : Computable a) : Computable fun x => |a x| := by
  simp only [abs_eq_max_neg,max_def]
  fun_prop

@[fun_prop] theorem qPow (ha : Computable a) (hu : Computable u) :
    Computable fun x => a x ^ u x := by
  exact recur (a := fun x n => a x^n) (step := fun t => t.2.2 * a t.1)
    hu (by simp; fun_prop) (by fun_prop) (fun x n => pow_succ _ _)

theorem solve {F : X → ℕ} {p : X → ℕ → Prop}
    (h : ComputablePred fun t : X × ℕ => p t.1 t.2)
    (e : ∀ x n, p x n ↔ n = F x) : Computable F := by
  classical
  have ex (x) : ∃ n, p x n := ⟨_,(e _ _).mpr rfl⟩
  exact (Computable.find h ex).of_eq fun x => (e _ _).mp (Nat.find_spec (ex x))

theorem solveQ {a : X → ℚ} {p : X → ℚ → Prop}
    (h : ComputablePred fun t : X × ℚ => p t.1 t.2)
    (e : ∀ x n, p x n ↔ n = a x) : Computable a := by
  classical
  let r (x : X) (n : ℕ) := p x (rat n)
  have b : ComputablePred fun t : X × ℕ => r t.1 t.2 := pull h (fst.pair (comp_rat.comp snd))
  have ex (x) : ∃ n, r x n := ⟨_,(e _ _).mpr (pack_spec _)⟩
  exact (comp_rat.comp (Computable.find b ex)).of_eq fun x => (e _ _).mp (Nat.find_spec (ex x))

@[fun_prop] theorem qInv (ha : Computable a) : Computable fun x => (a x)⁻¹ := by
  apply solveQ (p := fun x y => (a x = 0 ∧ y = 0) ∨ a x * y = 1) (by fun_prop)
  intro x y
  by_cases z : a x = 0
  · simp [z]
  simp [z,← one_div,eq_div_iff z,mul_comm]

@[fun_prop] theorem qDiv (ha : Computable a) (hb : Computable b) :
    Computable fun x => a x / b x := by simp only [div_eq_mul_inv]; fun_prop

end Eff
end FeedbackProof
end
