module

public import SwitchingUES.Proof.Halting
public import SwitchingUES.Proof.Circuit

/-! Closure under finite choices and exact polynomial encoding of the stack primitives. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)

variable {X J A : Type} {V : X → J → ℝ} {f g : X → I}

theorem Gate.constant (V : X → J → ℝ) (p : Prop) : Gate V (fun _ => p) := by
  by_cases h : p
  · exact (Gate.eq Poly.zero Poly.zero).congr (by simp [h])
  · exact (Gate.eq Poly.zero Poly.one).congr (by simp [h])

theorem Gate.finite {α : Type} [Fintype α] {R : X → α → Prop}
    (h : ∀ a, Gate V (fun x => R x a)) : Gate V (fun x => ∃ a, R x a) := by
  classical
  suffices ∀ u : Finset α, Gate V (fun x => ∃ a ∈ u, R x a) by simpa using this .univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using Gate.constant V False
  | @insert a u ha ih => exact ((h a).or ih).congr (by simp)

theorem Gate.all {α : Type} [Fintype α] {R : X → α → Prop}
    (h : ∀ a, Gate V (fun x => R x a)) : Gate V (fun x => ∀ a, R x a) := by
  classical
  suffices ∀ u : Finset α, Gate V (fun x => ∀ a ∈ u, R x a) by simpa using this .univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using Gate.constant V True
  | @insert a u ha ih => exact ((h a).and ih).congr (by simp)

def Wire (V : X → J → ℝ) (f : X → I) := Poly V (fun x => (f x).val)

namespace Wire

theorem fst (h : Wire V f) (C : Box A) : Wire (extend V C) (fun p => f p.1) :=
  Poly.fst h C

theorem snd (C : Box A) (i : C.idx) : Wire (extend V C) (fun p => C.get p.2 i) :=
  Poly.snd C i

theorem bound : Wire (extend V single) Prod.snd := snd single ()

theorem eq (h : Wire V f) (k : Wire V g) : Gate V (fun x => f x = g x) :=
  (Gate.eq h k).congr (fun _ => Subtype.ext_iff.symm)

theorem le (h : Wire V f) (k : Wire V g) :
    Gate V (fun x => (f x).val ≤ (g x).val) := by
  let R (x : X) (t : I) := (f x).val + t.val = (g x).val
  have b := Gate.bind single (R := R)
    (Gate.eq (Poly.add (h.fst single) bound) (k.fst single))
  apply b.congr
  intro x
  constructor
  · rintro ⟨t,he⟩
    exact he ▸ le_add_of_nonneg_right t.property.1
  · intro he
    exact ⟨⟨_,sub_nonneg.mpr he,sub_le_self _ (f x).property.1 |>.trans (g x).property.2⟩,
      add_sub_cancel _ _⟩

theorem stampW {α : Type} [Fintype α] (h : Wire V f) (a : α) :
    Wire V (fun x => stamp a (f x)) := by
  let r := (2 * (Fintype.card α : ℚ) + 1)
  simpa [Wire,stamp,r] using ((Poly.nat (V := V) (2 * number a)).add h).div r

theorem bottomW : Wire V (fun _ => bottom) := Poly.zero

theorem one (h : Wire V f) : Wire V (fun x => digits.one (f x)) := by
  simpa [Wire,digits] using Poly.div h 4

theorem mark (h : Wire V f) : Wire V (fun x => digits.mark (f x)) := by
  simpa [Wire,digits] using ((Poly.rat 3).add h).div 4

theorem prepareW (h : Wire V f) : Wire V (fun x => prepare (f x)) := by
  simpa [Wire,prepare] using ((Poly.rat 7).add h).div 8

theorem halveW (h : Wire V f) : Wire V (fun x => halve (f x)) := by
  simpa [Wire,halve] using Poly.div h 2

theorem wordW (h : Wire V f) (l : List Γ') : Wire V (fun x => word l (f x)) := by
  induction l with
  | nil => exact h.stampW (none : Store)
  | cons a _ ih => exact ih.stampW (some a)

end Wire

def ArrayW {α : Type} (V : X → J → ℝ) (z : X → α → I) :=
  ∀ i, Wire V (fun x => z x i)

namespace ArrayW
variable {α : Type} {z y : X → α → I}

theorem fst (h : ArrayW V z) (C : Box A) : ArrayW (extend V C) (fun p => z p.1) :=
  fun i => (h i).fst C

theorem bound [Fintype α] : ArrayW (extend V (cube α)) Prod.snd :=
  fun i => Wire.snd (cube α) i

theorem eq [Fintype α] (h : ArrayW V z) (k : ArrayW V y) :
    Gate V (fun x => z x = y x) :=
  (Gate.all (R := fun x i => z x i = y x i) (fun i => (h i).eq (k i))).congr
    (fun _ => funext_iff.symm)

theorem update [DecidableEq α] (h : ArrayW V z) (i : α) (k : Wire V f) :
    ArrayW V (fun x => Function.update (z x) i (f x)) := by
  intro j
  by_cases hj : j = i
  · simpa [hj] using k
  · simpa [hj] using h j

end ArrayW

end SwitchingUES.Registers
