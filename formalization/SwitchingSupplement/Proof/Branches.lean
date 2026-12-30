module

public import SwitchingSupplement.Proof.ComplexCode

/-! Uniform branching on finite labels, including optional and disjoint indices. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable

variable {X A : Type} [Context X] [Primcodable A] {I J : X → Type} [∀ x, Named (I x)]
  [∀ x, Named (J x)] {m : (x : X) → Option (I x)} {u : (x : X) → I x ⊕ J x}

theorem M.bool {a : X → Bool} (h : M a) : Checks fun x => a x = true := h.eq (M.const true)
theorem C.option {a : X → A} {f : (x : X) → I x → A} (h : M m)
    (e : C a) (g : RV f) : C fun x => (m x).elim (a x) (f x) := by
  obtain ⟨v,c,b⟩ := g
  refine ((h.run.eq (C.const 0)).choose e ((C.input.join (h.run.natSub (C.const 1))).lift c)).congr ?_
  intro x
  cases m x with
  | none => rfl
  | some i => exact b ⟨x,i⟩

theorem C.sum {f : (x : X) → I x → A} {g : (x : X) → J x → A} (h : M u)
    (e : RV f) (k : RV g) : C fun x => Sum.elim (f x) (g x) (u x) := by
  obtain ⟨v,c,b⟩ := e
  obtain ⟨w,d,a⟩ := k
  have t := h.run.unpair
  have r := C.input.join t.snd
  refine ((t.fst.eq (C.const 0)).choose (r.lift c) (r.lift d)).congr ?_
  intro x
  cases u x with
  | inl i =>
    change (if (Nat.unpair (Nat.pair 0 (name i))).1 = 0 then
      v (Nat.pair (Uniform.input x) (Nat.unpair (Nat.pair 0 (name i))).2) else _) = f x i
    rw [Nat.unpair_pair]; exact b ⟨x,i⟩
  | inr j =>
    change (if (Nat.unpair (Nat.pair 1 (name j))).1 = 0 then _ else
      w (Nat.pair (Uniform.input x) (Nat.unpair (Nat.pair 1 (name j))).2)) = g x j
    rw [Nat.unpair_pair]; exact a ⟨x,j⟩

theorem Al.option {a : X → ℝ} {f : (x : X) → I x → ℝ} (h : M m)
    (e : Al a) (g : AV f) : Al fun x => (m x).elim (a x) (f x) := by
  obtain ⟨s,c,b⟩ := e
  obtain ⟨t,d,l⟩ := g
  refine ⟨_,C.option h c (f := fun x i => t ⟨x,i⟩) d,fun x v hv => ?_⟩
  dsimp only
  cases m x with
  | none => exact b x v hv
  | some i => exact l ⟨x,i⟩ v hv

theorem Al.sum {f : (x : X) → I x → ℝ} {g : (x : X) → J x → ℝ} (h : M u)
    (e : AV f) (k : AV g) : Al fun x => Sum.elim (f x) (g x) (u x) := by
  obtain ⟨s,c,b⟩ := e
  obtain ⟨t,d,l⟩ := k
  refine ⟨_,C.sum h (f := fun x i => s ⟨x,i⟩) (g := fun x i => t ⟨x,i⟩) c d,
    fun x v hv => ?_⟩
  dsimp only
  cases u x with
  | inl i => exact b ⟨x,i⟩ v hv
  | inr j => exact l ⟨x,j⟩ v hv

theorem AV.option {f : (x : X) → Option (I x) → ℝ}
    (a : Al (fun x => f x none)) (g : AV (fun x i => f x (some i))) : AV f := by
  apply Al.congr (Al.option (m := fun z : Σ x, Option (I x) => z.2) index
    (a.via base) (g.via base))
  rintro ⟨x,_|i⟩ <;> rfl

theorem AV.sum {f : (x : X) → I x ⊕ J x → ℝ}
    (a : AV (fun x i => f x (Sum.inl i))) (g : AV (fun x i => f x (Sum.inr i))) : AV f := by
  apply Al.congr (Al.sum (u := fun z : Σ x, I x ⊕ J x => z.2) index
    (a.via base) (g.via base))
  rintro ⟨x,i|j⟩ <;> rfl

end SwitchingUES.Supplement.Uniform
