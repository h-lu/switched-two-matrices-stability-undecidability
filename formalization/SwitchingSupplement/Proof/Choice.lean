module

public import SwitchingSupplement.Proof.Array

/-! Dovetail semidecision procedures to choose a certificate for every dimension. Finite tables are searched by lists of labelled entries. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable
open Nat.Partrec (Code)

abbrev Trial := Σ _ : ℕ, ℕ

theorem C.main : C (fun x : ℕ => x) := C.input
theorem C.dim : C (fun z : Trial => z.1) := base.run
theorem C.trial : C (fun z : Trial => z.2) := index.run

theorem Semi.select {p : ℕ → ℕ → Prop} (h : Semi fun z : Trial => p z.1 z.2)
    (ex : ∀ d, ∃ y, p d y) : ∃ f, C f ∧ ∀ d, p d (f d) := by
  classical
  obtain ⟨P,hP,e⟩ := h
  obtain ⟨c,t⟩ := ceSource _ hP
  let a (d k : ℕ) := Code.evaln (Nat.unpair k).2 c (Nat.pair d (Nat.unpair k).1)
  let Q (d k : ℕ) := a d k ≠ none
  have hq : ComputablePred fun z : ℕ × ℕ => Q z.1 z.2 :=
    (Eff.eq (Code.primrec_evaln.to_comp.comp (((snd.comp (unpair.comp snd)).pair (const c)).pair
      (natPair fst (fst.comp (unpair.comp snd))))) (const none)).not
  have spec (d y) : p d y ↔ ∃ k, Code.evaln k c (Nat.pair d y) ≠ none := by
    refine (e ⟨d,y⟩).symm.trans ?_
    rw [t,Part.dom_iff_mem]
    change (∃ v, v ∈ c.eval (Nat.pair d y)) ↔ _
    simp only [Code.evaln_complete,Option.ne_none_iff_exists]
    rw [exists_comm]
    simp only [Option.mem_def,eq_comm (a := some _)]
  have u (d) : ∃ k, Q d k := by
    obtain ⟨y,hy⟩ := ex d
    obtain ⟨k,hk⟩ := (spec d y).mp hy
    exact ⟨Nat.pair y k,by simpa [Q,a] using hk⟩
  exact ⟨fun d => (Nat.unpair (Nat.find (u d))).1,
    C.root.mpr (fst.comp (unpair.comp (Computable.find hq u))),
    fun d => (spec _ _).mpr ⟨_,Nat.find_spec (u d)⟩⟩

variable {X A Y : Type} [Context X] [Context Y] [Primcodable A] [Inhabited A]
  {I : X → Type} [∀ x, Named (I x)]

def attempt (A : Type) [Primcodable A] [Inhabited A] (z : Trial) := Programs.read A z.2

theorem C.attempt (A : Type) [Primcodable A] [Inhabited A] :
    C (attempt A) := C.trial.lift Programs.cRead

theorem select {p : ℕ → A → Prop} (h : Semi fun z : Trial => p z.1 (attempt A z))
    (ex : ∀ d, ∃ y, p d y) : ∃ f, C f ∧ ∀ d, p d (f d) := by
  obtain ⟨f,c,e⟩ := h.select (p := fun d y => p d (Programs.read A y)) (by
    intro d
    obtain ⟨y,hy⟩ := ex d
    exact ⟨Encodable.encode y,by simpa using hy⟩)
  exact ⟨_,c.lift Programs.cRead,e⟩

def lookup {K : Type} [Named K] (l : List A) (i : K) := (l[name i]?).getD default

theorem C.lookup {l : X → List A} (h : C l) {i : ∀ x, I x} (hi : M i) :
    C fun x => lookup (l x) (i x) := (h.get hi.run).getD (C.const default)

theorem RV.lookup {l : X → List A} (h : C l) : RV fun x => lookup (K := I x) (l x) :=
  (h.restrict base).lookup index

omit [Primcodable A] in
theorem store {K : Type} [Named K] [Fintype K] (a : K → A) : ∃ l : List A, lookup l = a := by
  classical
  let n := Finset.univ.sup (name (A := K)) + 1
  let g (i : Fin n) := if h : ∃ k : K, name k = i.val then a h.choose else default
  refine ⟨List.ofFn g,funext fun i => ?_⟩
  have hi : name i < n := Nat.lt_succ_of_le (Finset.le_sup (f := name) (Finset.mem_univ _))
  simp only [lookup,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]
  simp [g]

end SwitchingUES.Supplement.Uniform
