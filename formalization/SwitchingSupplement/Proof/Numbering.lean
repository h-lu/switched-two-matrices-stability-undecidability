module

public import SwitchingSupplement.Proof.Listing

/-! Uniform bijections to the finite index types of the approved tables. Quantified sums and tests retain every index. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable

variable {X Y : Type} [Context X] [Context Y] {I J : X → Type} [∀ x, Named (I x)]
  [∀ x, Named (J x)] {A : Type} [Primcodable A] {m n : X → ℕ} {r : Y → X}

structure Numbering (I : X → Type) [∀ x, Named (I x)] where
  size : X → ℕ
  e : (x : X) → I x ≃ Fin (size x)
  count : C size
  forward : M (fun z : Sigma I => e z.1 z.2)
  backward : M (fun z : Σ x, Fin (size x) => (e z.1).symm z.2)

theorem Numbering.apply (N : Numbering I) (hr : Over r) {i : (y : Y) → I (r y)}
    (h : M i) : M (fun y => N.e (r y) (i y)) := N.forward.restrict (hr.extend h)

theorem Numbering.inv (N : Numbering I) (hr : Over r) {i : (y : Y) → Fin (N.size (r y))}
    (h : M i) : M (fun y => (N.e (r y)).symm (i y)) :=
  N.backward.restrict (hr.extend (K := fun x => Fin (N.size x)) h)

theorem Listed.number (h : Listed I) : Nonempty (Numbering I) := by
  obtain ⟨l,c,h⟩ := h.unique
  let u (x : X) : Fin (l x).length ≃ I x := Equiv.ofBijective (l x).get
    ⟨fun _ _ => (h x).1.get_inj_iff.mp,fun i => List.get_of_mem ((h x).2 i)⟩
  have count : C fun x => (l x).length := c.run.length.congr fun _ => List.length_map _
  refine ⟨fun x => (l x).length,fun x => (u x).symm,count,?_,?_⟩
  · apply M.fin
    refine (index.run.idxOf (c.run.restrict (base (I := I)))).congr ?_
    rintro ⟨x,i⟩
    obtain ⟨j,rfl⟩ := (u x).surjective i
    change ((l x).map name).idxOf (name (u x j)) = ((u x).symm (u x j)).val
    rw [Equiv.symm_apply_apply]
    have le : j.val < ((l x).map name).length := by simp
    have w := List.get_idxOf ((h x).1.map Named.inj) ⟨j.val,le⟩
    rw [List.get_eq_getElem,List.getElem_map] at w
    exact w
  refine (((c.run.restrict (base (I := fun x => Fin (l x).length))).get (index (I := fun x => Fin (l x).length)).val).getD
    (C.const 0)).congr ?_
  rintro ⟨x,j⟩
  change (((l x).map name)[j.val]?).getD 0 = name ((l x).get j)
  rw [List.getElem?_map,List.getElem?_eq_getElem j.isLt]
  rfl

theorem Listed.card [∀ x, Fintype (I x)] (h : Listed I) :
    C fun x => Fintype.card (I x) := by
  obtain ⟨n⟩ := h.number
  exact n.count.congr fun x => ((Fintype.card_congr (n.e x)).trans (Fintype.card_fin _)).symm

open scoped Classical

omit [Context X] [∀ x, Named (I x)] in
theorem sum_map [∀ x, Fintype (I x)] {l : ∀ x, List (I x)}
    (h : ∀ x, (l x).Nodup ∧ ∀ i, i ∈ l x) (x : X)
    {R : Type} [AddCommMonoid R] (v : I x → R) :
    ((l x).map v).sum = ∑ i, v i := by
  have e : (l x).toFinset = Finset.univ := by ext; simp [(h x).2]
  rw [← List.sum_toFinset v (h x).1,e]

omit [Context X] [∀ x, Named (I x)] in
theorem prod_map [∀ x, Fintype (I x)] {l : ∀ x, List (I x)}
    (h : ∀ x, (l x).Nodup ∧ ∀ i, i ∈ l x) (x : X)
    {R : Type} [CommMonoid R] (v : I x → R) :
    ((l x).map v).prod = ∏ i, v i := by
  have e : (l x).toFinset = Finset.univ := by ext; simp [(h x).2]
  rw [← List.prod_toFinset v (h x).1,e]

theorem cSumRat : Computable (List.sum (α := ℚ)) := by
  exact (Eff.foldr Computable.id (const 0) (g := fun _ => (· + ·))
    (qAdd (fst.comp snd) (snd.comp snd))).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons q l ih => exact congrArg (q + ·) ih

theorem Listed.sumQ [∀ x, Fintype (I x)] {v : ∀ x, I x → ℚ} (h : Listed I)
    (hv : C (fun z : Sigma I => v z.1 z.2)) : C (fun x => ∑ i, v x i) := by
  obtain ⟨l,c,e⟩ := h.unique
  exact ((c.collect (f := v) hv).lift cSumRat).congr fun x => sum_map e x _

theorem Entries.forall {l : ∀ x, List (I x)} {p : ∀ x, I x → Prop} (h : Entries l)
    (hp : Checks fun z : Sigma I => p z.1 z.2) : Checks (fun x => ∀ i ∈ l x, p x i) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,u⟩ := hp
  refine ⟨_,all_mem ha (r := fun x i => b (Nat.pair x i))
    (pull hb (natPair fst snd)),fun x => ?_⟩
  rw [e]
  simp only [List.forall_mem_map]
  exact forall_congr' fun i => imp_congr_right fun _ => u ⟨x,i⟩

theorem Listed.all {p : ∀ x, I x → Prop} (h : Listed I)
    (hp : Checks fun z : Sigma I => p z.1 z.2) : Checks (fun x => ∀ i, p x i) := by
  obtain ⟨l,c,e⟩ := h
  exact (c.forall (p := p) hp).congr fun x => by simp only [e, forall_true_left]

end SwitchingUES.Supplement.Uniform
