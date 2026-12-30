/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/FiniteLists.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.FractionOps

/-!
# Finite arrays, Cartesian products, rational sums and computable loops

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

@[fun_prop] theorem flatten {l : X → List (List Y)} (h : Computable l) :
    Computable fun x => (l x).flatten := Primrec.list_flatten.to_comp.comp h

@[fun_prop] theorem rev {l : X → List Y} (h : Computable l) :
    Computable fun x => (l x).reverse := Primrec.list_reverse.to_comp.comp h

theorem flatMap {l : X → List Y} {g : X → Y → List Z}
    (hl : Computable l) (hg : Computable fun t : X × Y => g t.1 t.2) :
    Computable fun x => (l x).flatMap (g x) := by
  exact (flatten (map hl hg)).of_eq fun _ => List.flatMap_def.symm

theorem foldr {l : X → List Y} {a : X → Z} {g : X → Y → Z → Z}
    (hl : Computable l) (ha : Computable a)
    (hg : Computable fun t : X × Y × Z => g t.1 t.2.1 t.2.2) :
    Computable fun x => (l x).foldr (g x) (a x) := by
  simp only [List.foldr_eq_foldl_reverse]
  apply fold (rev hl) ha
  exact hg.comp (fst.pair ((snd.comp snd).pair (fst.comp snd)))

theorem sumQ {s : X → ℕ → ℚ} (hu : Computable u)
    (hs : Computable fun t : X × ℕ => s t.1 t.2) :
    Computable fun x => ∑ j ∈ Finset.range (u x), s x j := by
  refine recur (a := fun x n => ∑ j ∈ Finset.range n, s x j)
    (step := fun t => t.2.2 + s t.1 t.2.1) hu (by simp; fun_prop)
    (qAdd (snd.comp snd) (hs.comp (fst.pair (fst.comp snd)))) ?_
  exact fun _ _ => Finset.sum_range_succ _ _

def tab (n : ℕ) (g : ℕ → Y) := (List.range n).map g

omit [Primcodable Y] in
theorem lookup {n i : ℕ} (hi : i < n) (g : ℕ → Y) (y : Y) :
    ((tab n g)[i]?).getD y = g i := by simp [tab,List.getElem?_range hi]

theorem table {g : X → ℕ → Y} (hu : Computable u)
    (hg : Computable fun x : X × ℕ => g x.1 x.2) :
    Computable fun x => tab (u x) (g x) := Eff.map (listRange hu) hg

end Eff
end FeedbackProof
end
