/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/FractionCode.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies and retained the needed computational rules. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.Programs

/-!
# Computing with the exact signed fractions of the input records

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

def intCode (a : ℤ) := Nat.pair a.toNat (-a).toNat

theorem int_spec (a : ℤ) : integer (intCode a) = a := by
  simp [integer,intCode]

theorem rat_onto (q : ℚ) : ∃ n, rat n = q := by
  refine ⟨Nat.pair (intCode q.num) (q.den-1),?_⟩
  have e : ((q.den-1 : ℕ):ℚ)+1 = q.den := by
    exact_mod_cast Nat.sub_add_cancel q.den_pos
  simp only [rat,Nat.unpair_pair,int_spec,e,Rat.num_div_den]

def pos (n : ℕ) := n.unpair.1.unpair.1
def neg (n : ℕ) := n.unpair.1.unpair.2
def den (n : ℕ) := n.unpair.2 + 1

theorem den_pos (n : ℕ) : 0 < den n := Nat.succ_pos _

theorem rat_eq (n : ℕ) : rat n = ((pos n:ℚ)-neg n)/den n := by
  simp [pos,neg,den,rat,integer]

theorem eq_test (i j : ℕ) : rat i = rat j ↔
    pos i*den j + neg j*den i = pos j*den i + neg i*den j := by
  have a : (den i : ℚ) ≠ 0 := by exact_mod_cast (den_pos i).ne'
  have b : (den j : ℚ) ≠ 0 := by exact_mod_cast (den_pos j).ne'
  rw [rat_eq,rat_eq j,div_eq_div_iff a b,sub_mul,sub_mul,sub_eq_sub_iff_add_eq_add]
  norm_cast

theorem lt_test (i j : ℕ) : rat i < rat j ↔
    pos i*den j + neg j*den i < pos j*den i + neg i*den j := by
  have a : (0:ℚ) < den i := by exact_mod_cast den_pos i
  have b : (0:ℚ) < den j := by exact_mod_cast den_pos j
  rw [rat_eq,rat_eq j,div_lt_div_iff₀ a b,sub_mul,sub_mul]
  have e {a b c d : ℚ} : a-b < c-d ↔ a+d < c+b := by constructor <;> intro <;> linarith
  rw [e]
  norm_cast

theorem prim_pos : Primrec pos :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem prim_neg : Primrec neg :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
theorem prim_den : Primrec den := Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)

theorem prim_cross : Primrec₂ fun i j => pos i*den j + neg j*den i :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (prim_pos.comp Primrec.fst) (prim_den.comp Primrec.snd))
    (Primrec.nat_mul.comp (prim_neg.comp Primrec.snd) (prim_den.comp Primrec.fst))

theorem prim_eq : PrimrecRel fun i j => rat i = rat j :=
  (Primrec.eq.comp₂ prim_cross prim_cross.swap).of_eq fun i j => (eq_test i j).symm

theorem prim_lt : PrimrecRel fun i j => rat i < rat j :=
  (Primrec.nat_lt.comp₂ prim_cross prim_cross.swap).of_eq fun i j => (lt_test i j).symm

def canonical (i : ℕ) := ∀ j < i, rat j ≠ rat i
instance : DecidablePred canonical := fun i => Nat.decidableBallLT i (fun j _ => rat j ≠ rat i)

theorem prim_canonical : PrimrecPred canonical :=
  prim_eq.not.forall_lt.comp Primrec.id Primrec.id

def pack (q : ℚ) := Nat.find (rat_onto q)

theorem pack_spec (q : ℚ) : rat (pack q) = q := Nat.find_spec (rat_onto q)

theorem least (q : ℚ) : canonical (pack q) :=
  fun _ lt e => Nat.find_min (rat_onto q) lt (e.trans (pack_spec q))

theorem pack_eq (n : ℕ) (h : canonical n) : pack (rat n) = n := by
  have l : pack (rat n) ≤ n := Nat.find_min' _ rfl
  exact l.eq_or_lt.elim id (fun b => (h _ b (pack_spec _)).elim)

def equivQ : ℚ ≃ {n // canonical n} :=
  ⟨fun q => ⟨pack q,least q⟩,fun n => rat n.1,pack_spec,fun n => Subtype.ext (pack_eq _ n.2)⟩

/-- This local computability structure uses the least code of each fraction.
All program interfaces still take and return the original natural numbers. -/
scoped instance ratCoding : Primcodable ℚ :=
  letI := Primcodable.subtype prim_canonical
  Primcodable.ofEquiv _ equivQ

theorem comp_pack : Computable pack := by
  exact Computable.encode (α := ℚ)

theorem comp_by_pack {q : X → ℚ} (h : Computable fun x => pack (q x)) : Computable q := by
  apply Computable.encode_iff.mp
  exact h

theorem comp_rat : Computable rat := by
  apply comp_by_pack
  exact Computable.find (P := fun x n => rat n = rat x) prim_eq.swap.computablePred
    (fun x => rat_onto (rat x))

end Eff
end FeedbackProof
end
