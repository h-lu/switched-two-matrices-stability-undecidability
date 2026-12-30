/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/Stages.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.FiniteLists

/-!
# Monotone stage approximations and closure of semidecision procedures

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

open Nat.Partrec.Code

def tracks (t : X × ℕ → Bool) (p : X → Prop) :=
  Computable t ∧ (∀ x i j, i ≤ j → t (x,i) = true → t (x,j) = true) ∧
    ∀ x, p x ↔ ∃ i, t (x,i) = true

theorem stages (h : REPred p) : ∃ t, tracks t p := by
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  let t (x : X × ℕ) := (evaln x.2 c (encode x.1)).isSome
  refine ⟨t,Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
    ((snd.pair (const c)).pair (Computable.encode.comp fst))),?_,?_⟩
  · intro x i j le b
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp b
    exact Option.isSome_iff_exists.mpr ⟨a,evaln_mono le ha⟩
  intro x
  have eq : (eval c (encode x)).Dom ↔ p x := by
    rw [e]
    simp [Part.dom_iff_mem]
  rw [← eq,Part.dom_iff_mem]
  simp only [t,evaln_complete,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

theorem re_inter (hp : REPred p) (hq : REPred q) : REPred fun x => p x ∧ q x := by
  obtain ⟨t,ht,mt,et⟩ := stages hp
  obtain ⟨s,hs,ms,es⟩ := stages hq
  refine (re_ex (Eff.and (of_bool ht) (of_bool hs))).of_eq fun x => ?_
  rw [et x,es x]
  constructor
  · exact fun ⟨i,b,c⟩ => ⟨⟨i,b⟩,i,c⟩
  rintro ⟨⟨i,b⟩,⟨j,c⟩⟩
  exact ⟨max i j,mt x i _ (le_max_left _ _) b,ms x j _ (le_max_right _ _) c⟩

theorem re_union (hp : REPred p) (hq : REPred q) : REPred fun x => p x ∨ q x := by
  obtain ⟨t,ht,_,et⟩ := stages hp
  obtain ⟨s,hs,_,es⟩ := stages hq
  refine (re_ex (Eff.or (of_bool ht) (of_bool hs))).of_eq fun x => ?_
  rw [et x,es x,exists_or]

theorem re_exists {r : X × ℕ → Prop} (h : REPred r) :
    REPred fun x => ∃ i, r (x,i) := by
  obtain ⟨t,ht,_,et⟩ := stages h
  have c : Computable fun x : X × ℕ => t ((x.1,x.2.unpair.1),x.2.unpair.2) := by fun_prop
  refine (re_ex (of_bool c)).of_eq fun x => ?_
  simp only [et]
  exact ⟨fun ⟨n,b⟩ => ⟨_,_,b⟩,fun ⟨i,j,b⟩ => ⟨Nat.pair i j,by simpa⟩⟩

theorem search {p : X × ℕ → Prop} (h : REPred p) :
    ∃ a : X →. ℕ, Partrec a ∧ (∀ x, (a x).Dom ↔ ∃ i, p (x,i)) ∧
      ∀ x i, i ∈ a x → p (x,i) := by
  classical
  obtain ⟨t,ht,_,et⟩ := stages h
  let b (x : X) (j : ℕ) := t ((x,j.unpair.1),j.unpair.2) = true
  have c : ComputablePred fun x : X × ℕ => b x.1 x.2 :=
    of_bool (show Computable fun x : X × ℕ => t ((x.1,x.2.unpair.1),x.2.unpair.2) by fun_prop)
  let a (x : X) := Nat.rfind fun i => Part.some (decide (b x i))
  have ca : Partrec a := Partrec.rfind c.decide.partrec
  refine ⟨_,ca.map (fst.comp (unpair.comp snd)).to₂,?_,?_⟩
  · intro x
    change (a x).Dom ↔ _
    have e : (a x).Dom ↔ ∃ i, b x i := search_dom (b x)
    simp only [e,et,b]
    exact ⟨fun ⟨n,h⟩ => ⟨_,_,h⟩,fun ⟨i,j,h⟩ => ⟨Nat.pair i j,by simpa⟩⟩
  intro x i hi
  obtain ⟨n,hn,rfl⟩ := (Part.mem_map_iff _).mp hi
  have z : b x n := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  exact (et _).mpr ⟨_,z⟩

end Eff
end FeedbackProof
end
