module

public import SwitchingSupplement.Proof.Labels

/-! Finite index spaces with a computable list of labels. The enumeration may have duplicates until a sum or a numbering needs unique representatives. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable
variable {X Y : Type} [Context X] [Context Y] {I J : X → Type}
  [∀ x, Named (I x)] [∀ x, Named (J x)] {A : Type} [Primcodable A]

def Entries (l : ∀ x, List (I x)) := C fun x => (l x).map name

def Listed (I : X → Type) [∀ x, Named (I x)] :=
  ∃ l : ∀ x, List (I x), Entries l ∧ ∀ x i, i ∈ l x

variable {l : ∀ x, List (I x)} {f : ∀ x, I x → A} {r : Y → X}

theorem Entries.run (h : Entries l) : C fun x => (l x).map name := h

theorem Entries.via (h : Entries l) (e : Over r) :
    Entries (fun y => l (r y)) := h.run.restrict e

theorem Listed.via (h : Listed I) (e : Over r) :
    Listed (fun y => I (r y)) := by
  obtain ⟨l,hl,t⟩ := h
  exact ⟨_,hl.via e,fun _ _ => t _ _⟩

theorem Entries.collect (h : Entries l) (hf : C (fun z : Sigma I => f z.1 z.2)) :
    C fun x => (l x).map (f x) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨a,ha,k⟩ := hf
  refine ⟨_,Eff.map hp (g := fun x i => a (Nat.pair x i))
    (ha.comp (natPair fst snd)),fun x => ?_⟩
  rw [e,List.map_map]
  exact List.map_congr_left (fun i _ => k ⟨x,i⟩)

theorem Entries.rename {g : ∀ x, I x → J x} (h : Entries l)
    (hg : M (fun z : Sigma I => g z.1 z.2)) :
    Entries fun x => (l x).map (g x) := by
  simp only [Entries,List.map_map]
  exact h.collect (f := fun x i => name (g x i)) hg.run

theorem Entries.flat {g : ∀ x, I x → List (J x)} (h : Entries l)
    (hg : Entries (fun z : Sigma I => g z.1 z.2)) :
    Entries fun x => (l x).flatMap (g x) := by
  simp only [Entries,List.map_flatMap]
  simp only [List.flatMap_def]
  exact (h.collect (f := fun x i => (g x i).map name) hg.run).flatten

theorem Entries.append {m : ∀ x, List (I x)} (h : Entries l) (k : Entries m) :
    Entries fun x => l x ++ m x := by
  simp only [Entries,List.map_append]
  exact h.run.append k.run

theorem Entries.cons {m : ∀ x, I x} (h : M m) (k : Entries l) :
    Entries fun x => m x :: l x := h.run.cons k.run

theorem Listed.fixed (T : Type) [Named T] [Fintype T] :
    Listed (fun _ : X => T) :=
  ⟨fun _ => Finset.univ.toList,C.const _,by simp⟩

theorem Entries.fin {n : X → ℕ} (h : C n) :
    Entries (fun x => List.finRange (n x)) := by
  refine h.range.congr fun x => ?_
  rw [← List.ofFn_eq_map]
  simpa [tab] using! tab_ofFn (n x) id
  
theorem Listed.fin {n : X → ℕ} (h : C n) :
    Listed (fun x => Fin (n x)) := ⟨_,Entries.fin h,fun _ _ => List.mem_finRange _⟩

theorem C.ofFn {n : X → ℕ} {g : (x : X) → Fin (n x) → A} (h : C n)
    (hg : C fun z : Σ x, Fin (n x) => g z.1 z.2) :
    C (fun x => List.ofFn (g x)) := by
  simp only [List.ofFn_eq_map]
  exact (Entries.fin h).collect (f := g) hg

theorem Listed.sum (h : Listed I) (g : Listed J) : Listed fun x => I x ⊕ J x := by
  obtain ⟨l,u,hl⟩ := h
  obtain ⟨m,v,hm⟩ := g
  refine ⟨_,(u.rename (g := fun _ => Sum.inl) (M.inl index)).append
    (v.rename (g := fun _ => Sum.inr) (M.inr index)),?_⟩
  intro x z
  cases z with
  | inl a => exact List.mem_append_left _ (List.mem_map_of_mem (hl _ a))
  | inr a => exact List.mem_append_right _ (List.mem_map_of_mem (hm _ a))

theorem Listed.option (h : Listed I) : Listed fun x => Option (I x) := by
  obtain ⟨l,u,hl⟩ := h
  refine ⟨_,Entries.cons M.none (u.rename (g := fun _ => some) index.some),?_⟩
  rintro x (_|i)
  · exact .head _
  exact .tail _ (List.mem_map_of_mem (hl _ i))

theorem Listed.prod (h : Listed I) (g : Listed J) : Listed fun x => I x × J x := by
  obtain ⟨l,u,hl⟩ := h
  obtain ⟨m,v,hm⟩ := g
  let k (x : X) (i : I x) := (m x).map (fun j => (i,j))
  refine ⟨_,u.flat (g := k) ?_,?_⟩
  · exact (v.via (base (I := I))).rename (g := fun z j => (z.2,j))
      ((index.restrict base).tuple index)
  rintro x ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,hl _ _,List.mem_map_of_mem (hm x j)⟩

theorem C.dedup {p : X → List ℕ} (h : C p) : C fun x => (p x).dedup := by
  let trim (n : ℕ) (l : List ℕ) := if l.idxOf n < l.length then l else n::l
  have ht (l : List ℕ) : l.foldr trim [] = l.dedup := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons,ih]
      simp only [trim,List.idxOf_lt_length_iff,List.mem_dedup,List.dedup_cons]
  apply h.lift (v := List.dedup)
  exact (Eff.foldr Computable.id (Computable.const []) (g := fun _ => trim)
    (Eff.choose (Eff.natLt (Primrec.list_idxOf.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (len (Computable.snd.comp Computable.snd))) (Computable.snd.comp Computable.snd) (list_cons.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))).of_eq ht

open scoped Classical

theorem Listed.unique (h : Listed I) :
    ∃ l : ∀ x, List (I x), Entries l ∧ ∀ x, (l x).Nodup ∧ ∀ i, i ∈ l x := by
  obtain ⟨l,u,hl⟩ := h
  exact ⟨fun x => (l x).dedup, u.run.dedup.congr (fun x => List.dedup_map_of_injective
    Named.inj (l x)),fun x => ⟨List.nodup_dedup _,fun i => List.mem_dedup.mpr (hl x i)⟩⟩

end SwitchingUES.Supplement.Uniform
