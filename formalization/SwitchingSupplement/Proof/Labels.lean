module

public import SwitchingSupplement.Proof.Operations

/-! Injective natural labels for varying finite types. A dependent sum appends an index to the discrete input. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff

class Named (A : Type) where
  name : A → ℕ
  inj : Function.Injective name

export Named (name)

instance : Named ℕ := ⟨id,Function.injective_id⟩
instance (n : ℕ) : Named (Fin n) := ⟨Fin.val,Fin.val_injective⟩
instance : Named Unit := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
instance : Named Bool := ⟨Bool.toNat,by rintro (_|_) (_|_) <;> simp⟩

variable {A B : Type} [Named A] [Named B]

@[simp] theorem same {a b : A} : name a = name b ↔ a = b := Named.inj.eq_iff

instance : Named (A × B) where
  name z := Nat.pair (name z.1) (name z.2)
  inj := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [Prod.ext_iff]

instance : Named (A ⊕ B) where
  name z := Sum.elim (fun a => Nat.pair 0 (name a)) (fun b => Nat.pair 1 (name b)) z
  inj := by rintro (a|b) (c|d) <;> simp

instance : Named (Option A) where
  name z := z.elim 0 fun a => name a + 1
  inj := by rintro (_|a) (_|b) <;> simp

instance (p : A → Prop) : Named (Subtype p) :=
  ⟨fun a => name a.val,Named.inj.comp Subtype.val_injective⟩

variable {X Y : Type} [Context X] [Context Y] {I J : X → Type} [∀ x, Named (I x)]
  [∀ x, Named (J x)] {a b : ∀ x, I x} {u : ∀ x, J x} {f : X → Y}

instance indexed {X : Type} [Context X] {I : X → Type} [∀ x, Named (I x)] :
    Context (Sigma I) where
  input z := Nat.pair (input z.1) (name z.2)
  level := Context.level X
  knows z v := knows z.1 v
  later z _ _ h e := Context.later z.1 _ _ h e

def M (a : ∀ x, I x) := C fun x => name (a x)

theorem M.run (h : M a) : C (fun x => name (a x)) := h

theorem M.restrict {K : Y → Type} [∀ y, Named (K y)] {m : ∀ y, K y}
    (h : M m) (e : Over f) : M (fun x => m (f x)) := h.run.restrict e

theorem M.val {n : X → ℕ} {i : ∀ x, Fin (n x)} (h : M i) :
    C (fun x => (i x).val) := h

theorem M.fin {n : X → ℕ} {i : ∀ x, Fin (n x)} (h : C (fun x => (i x).val)) : M i := h

theorem M.const (a : A) : M fun _ : X => a := C.const (name a)

theorem M.eq (h : M a) (k : M b) : Checks (fun x => a x = b x) :=
  (h.run.eq k.run).congr fun _ => same

theorem M.tuple (h : M a) (k : M u) : M fun x => (a x,u x) := h.run.join k.run

theorem M.left {m : (x : X) → I x × J x} (h : M m) : M (fun x => (m x).1) :=
  h.run.unpair.fst.congr fun _ => by
    change (Nat.unpair (Nat.pair _ _)).1 = _
    rw [Nat.unpair_pair]

theorem M.right {m : (x : X) → I x × J x} (h : M m) : M (fun x => (m x).2) :=
  h.run.unpair.snd.congr fun _ => by
    change (Nat.unpair (Nat.pair _ _)).2 = _
    rw [Nat.unpair_pair]

theorem M.inl (h : M a) : M (fun x => Sum.inl (β := J x) (a x)) :=
  (C.const 0).join h.run

theorem M.inr (h : M u) : M (fun x => Sum.inr (α := I x) (u x)) :=
  (C.const 1).join h.run

theorem M.some (h : M a) : M fun x => Option.some (a x) := h.run.natSucc

theorem M.none : M fun x => (Option.none : Option (I x)) := C.const 0

theorem index : M (fun z : Sigma I => z.2) :=
  C.input.unpair.snd.congr fun _ => by
    change (Nat.unpair (Nat.pair _ _)).2 = _
    rw [Nat.unpair_pair]

theorem base : Over (Sigma.fst (β := I)) :=
  ⟨C.input.unpair.fst.congr fun _ => by
    change (Nat.unpair (Nat.pair _ _)).1 = _
    rw [Nat.unpair_pair],fun _ _ e => e⟩

theorem Over.extend {K : Y → Type} [∀ y, Named (K y)] {m : ∀ x, K (f x)}
    (h : Over f) (u : M m) : Over (fun x => (⟨f x,m x⟩ : Sigma K)) :=
  ⟨h.run.join u.run,fun _ _ e => h.keep _ _ e⟩

end SwitchingUES.Supplement.Uniform
