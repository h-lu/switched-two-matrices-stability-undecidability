/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/Semi.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies, omitted semi_both. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.Stages

/-!
# Partial semidecision procedures and rational cuts on promises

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
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

def Semi (D p : X → Prop) := onDomain REPred D p

theorem semi_of_re (h : REPred p) : Semi D p := ⟨p,h,fun _ _ => Iff.rfl⟩

theorem semi_of_comp (h : ComputablePred p) : Semi D p := semi_of_re h.to_re

theorem Semi.congr {R : X → Prop} (h : Semi D p) (e : ∀ x, R x → D x)
    (b : ∀ x, R x → (p x ↔ q x)) : Semi R q := by
  obtain ⟨s,c,k⟩ := h
  exact ⟨s,c,fun x hx => (k x (e x hx)).trans (b x hx)⟩

theorem Semi.iff (h : Semi D p) (b : ∀ x, D x → (p x ↔ q x)) : Semi D q :=
  h.congr (fun _ => id) b

theorem Semi.comp {f : Y → X} {R : Y → Prop} (h : Semi D p) (c : Computable f)
    (b : ∀ x, R x → D (f x)) : Semi R fun x => p (f x) := by
  obtain ⟨s,k,e⟩ := h
  exact ⟨_,re_pull k c,fun x hx => e _ (b x hx)⟩

theorem Semi.and (h : Semi D p) (l : Semi D q) : Semi D fun x => p x ∧ q x := by
  obtain ⟨s,k,e⟩ := h
  obtain ⟨t,u,v⟩ := l
  exact ⟨_,re_inter k u,fun x hx => and_congr (e _ hx) (v _ hx)⟩

theorem semi_exists {r : X → ℕ → Prop}
    (h : Semi (fun x : X × ℕ => D x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∃ n, r x n := by
  obtain ⟨s,c,e⟩ := h
  exact ⟨_,re_exists c,fun x hx => exists_congr fun n => e (x,n) hx⟩

theorem semi_Q {r : X → ℚ → Prop}
    (h : Semi (fun x : X × ℚ => D x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∃ q, r x q := by
  have b := semi_exists (D := D) (r := fun x n => r x (rat n))
    (h.comp (fst.pair (comp_rat.comp snd)) (fun _ => id))
  exact b.iff fun x _ => ⟨fun ⟨n,e⟩ => ⟨_,e⟩,fun ⟨q,e⟩ => ⟨pack q,by simpa [pack_spec]⟩⟩

def Lower (D : X → Prop) (v : X → ℝ) :=
  Semi (fun x : X × ℚ => D x.1) fun x => (x.2:ℝ) < v x.1
def Upper (D : X → Prop) (v : X → ℝ) :=
  Semi (fun x : X × ℚ => D x.1) fun x => v x.1 < (x.2:ℝ)
def Both (D : X → Prop) (v : X → ℝ) := Lower D v ∧ Upper D v

theorem Lower.atQ {f : Y → X} {R : Y → Prop} {a : Y → ℚ} (h : Lower D v)
    (c : Computable f) (b : ∀ x, R x → D (f x)) (q : Computable a) :
    Semi R fun x => (a x:ℝ) < v (f x) :=
  Semi.comp h (c.pair q) b

theorem Upper.atQ {f : Y → X} {R : Y → Prop} {a : Y → ℚ} (h : Upper D v)
    (c : Computable f) (b : ∀ x, R x → D (f x)) (q : Computable a) :
    Semi R fun x => v (f x) < (a x:ℝ) :=
  Semi.comp h (c.pair q) b

theorem Lower.comp {f : Y → X} {R : Y → Prop} (h : Lower D v) (c : Computable f)
    (b : ∀ x, R x → D (f x)) : Lower R fun x => v (f x) :=
  h.atQ (c.comp fst) (fun _ => b _) snd

theorem Upper.comp {f : Y → X} {R : Y → Prop} (h : Upper D v) (c : Computable f)
    (b : ∀ x, R x → D (f x)) : Upper R fun x => v (f x) :=
  h.atQ (c.comp fst) (fun _ => b _) snd

theorem Both.comp {f : Y → X} {R : Y → Prop} (h : Both D v) (c : Computable f)
    (b : ∀ x, R x → D (f x)) : Both R fun x => v (f x) :=
  ⟨h.1.comp c b,h.2.comp c b⟩

end Eff
end FeedbackProof
end
