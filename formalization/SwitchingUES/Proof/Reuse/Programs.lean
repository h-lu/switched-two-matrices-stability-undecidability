/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/Programs.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies, extracted four definitions from Model.lean, omitted unrelated program classifications. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Model
public import Mathlib.Computability.Reduce
public import Mathlib.Data.List.Sublists
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-!
# Rational codes, effective Boolean operations and existential search

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

/-- A signed integer in redundant, total natural-number notation. -/
def integer (n : ℕ) : ℤ := (n.unpair.1 : ℤ) - n.unpair.2

/-- Exact fraction. The denominator is stored one less than its positive value. -/
def rat (n : ℕ) : ℚ := (integer n.unpair.1 : ℚ) / ((n.unpair.2 : ℚ) + 1)

/-- All precision requests n require a rational within 2^(-n), with termination on the promise. -/
def approximable {X : Type} [encX : Primcodable X] (D : X → Prop) (v : X → ℝ) : Prop :=
  ∃ g : X × ℕ →. ℕ, Partrec g ∧
    ∀ x, D x → ∀ n : ℕ, ∃ q ∈ g (x, n), |(rat q : ℝ) - v x| ≤ (2 : ℝ)⁻¹ ^ n

/-- P agrees on D with a predicate from the indicated class. -/
def onDomain {X : Type} (C : (X → Prop) → Prop) (D P : X → Prop) : Prop :=
  ∃ Q, C Q ∧ ∀ x, D x → (Q x ↔ P x)

namespace Eff
open Computable Encodable
variable {X Y Z W : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]
  {p q : X → Prop} {f : X → Y} {u v : X → ℕ}

open Nat.Partrec (Code)
open Nat.Partrec.Code

theorem pull {p : Y → Prop} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun x => p (f x) := by
  classical
  exact Computable.computablePred (hp.decide.comp hf)

theorem re_pull {p : Y → Prop} (hp : REPred p) (hf : Computable f) :
    REPred fun x => p (f x) := Partrec.comp hp hf

theorem of_bool {f : X → Bool} (h : Computable f) : ComputablePred fun x => f x = true :=
  ComputablePred.computable_iff.mpr ⟨f,h,rfl⟩

theorem and (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x ∧ q x := by
  classical
  exact (of_bool (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq (by simp)

theorem or (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x ∨ q x := by
  classical
  exact (of_bool (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq (by simp)

theorem choose [DecidablePred p] {g : X → Y} (hp : ComputablePred p) (hf : Computable f)
    (hg : Computable g) : Computable fun x => if p x then f x else g x := by
  simpa [Bool.cond_decide] using Computable.cond hp.decide hf hg

theorem search_dom (P : ℕ → Prop) [DecidablePred P] :
    (Nat.rfind (fun i => Part.some (decide (P i)))).Dom ↔ ∃ n, P n := by
  exact (Nat.rfind_dom (p := fun i => Part.some (decide (P i)))).trans (by simp)

theorem re_ex {R : X × ℕ → Prop} (h : ComputablePred R) :
    REPred fun x => ∃ n, R (x,n) := by
  classical
  have a : Partrec (fun x => Nat.rfind (fun i => Part.some (decide (R (x,i))))) :=
    Partrec.rfind h.decide.partrec
  exact a.dom_re.of_eq fun x => search_dom (fun i => R (x,i))

end Eff
end FeedbackProof
end
