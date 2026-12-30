module

public import SwitchingSupplement.Proof.Quantifiers
public import SwitchingSupplement.Proof.Search

/-! Uniform algorithms on dependent finite data. Only the discrete input is available to the algorithms. Real variables enter through polynomial formulas. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff QE

class Context (X : Type) where
  input : X → ℕ
  level : ℕ
  knows : X → Env → Prop
  later : ∀ x v w, knows x v → (∀ i, (Nat.unpair i).1 < level → w i = v i) → knows x w

export Context (input knows)

instance : Context ℕ where
  input := id
  level := 0
  knows _ _ := True
  later := fun _ _ _ _ _ => trivial

variable {X Y : Type} [Context X] [Context Y] {A B D : Type}
  [Primcodable A] [Primcodable B] [Primcodable D]
  {f f' : X → A} {g : X → B} {p q : X → Prop} {r : X → Y}

def C (f : X → A) := ∃ h : ℕ → A, Computable h ∧ ∀ x, h (input x) = f x
def Checks (p : X → Prop) := ∃ h : ℕ → Prop, ComputablePred h ∧ ∀ x, h (input x) ↔ p x
def Semi (p : X → Prop) := ∃ h : ℕ → Prop, REPred h ∧ ∀ x, h (input x) ↔ p x

attribute [fun_prop] C Checks

theorem C.root {f : ℕ → A} : C f ↔ Computable f := by
  refine ⟨?_,fun h => ⟨_,h,fun _ => rfl⟩⟩
  rintro ⟨g,h,e⟩
  exact h.of_eq e

@[fun_prop] theorem C.const (a : A) : C (fun _ : X => a) :=
  ⟨_,Computable.const a,fun _ => rfl⟩

@[fun_prop] theorem C.input : C (input (X := X)) := ⟨_,Computable.id,fun _ => rfl⟩

theorem C.congr (h : C f) (e : ∀ x, f x = f' x) : C f' := funext e ▸ h

theorem C.via {u : Y → A} (h : C u) (e : C (fun x => Context.input (r x))) :
    C (fun x => u (r x)) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨t,ht,hk⟩ := e
  exact ⟨_,hu.comp ht,fun x => (congrArg u (hk x)).trans (he _)⟩

theorem C.lift (h : C f) {v : A → B} (hv : Computable v) : C fun x => v (f x) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,hv.comp ha,fun x => congrArg v (e x)⟩

@[fun_prop] theorem C.pair (h : C f) (k : C g) : C fun x => (f x,g x) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,j⟩ := k
  exact ⟨_,ha.pair hb,fun x => Prod.ext (e x) (j x)⟩

theorem C.lift₂ (h : C f) (k : C g) {op : A → B → D} (hv : Computable₂ op) :
    C fun x => op (f x) (g x) := (h.pair k).lift hv

theorem C.test (h : C f) {P : A → Prop} (hp : ComputablePred P) :
    Checks fun x => P (f x) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,pull hp ha,fun x => by rw [e]⟩

theorem C.semidecide (h : C f) {P : A → Prop} (hp : REPred P) :
    Semi fun x => P (f x) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,re_pull hp ha,fun x => by rw [e]⟩

theorem Checks.semi (h : Checks p) : Semi p := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha.to_re,e⟩

theorem Checks.congr (h : Checks p) (e : ∀ x, p x ↔ q x) : Checks q :=
  (funext fun x => propext (e x) : p = q) ▸ h

theorem Semi.congr (h : Semi p) (e : ∀ x, p x ↔ q x) : Semi q :=
  (funext fun x => propext (e x) : p = q) ▸ h

theorem Semi.and (h : Semi p) (k : Semi q) : Semi fun x => p x ∧ q x := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,j⟩ := k
  exact ⟨_,re_inter ha hb,fun x => and_congr (e x) (j x)⟩

@[fun_prop] theorem Checks.not (h : Checks p) : Checks fun x => ¬p x := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,ha.not,fun x => (e x).not⟩

@[fun_prop] theorem Checks.and (h : Checks p) (k : Checks q) : Checks fun x => p x ∧ q x := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,j⟩ := k
  exact ⟨_,Eff.and ha hb,fun x => and_congr (e x) (j x)⟩

@[fun_prop] theorem Checks.choose [DecidablePred p] (h : Checks p) (k : C f) (l : C f') :
    C fun x => if p x then f x else f' x := by
  classical
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,j⟩ := k
  obtain ⟨d,hd,r⟩ := l
  exact ⟨_,Eff.choose ha hb hd,fun x => by simp only [e,j,r]⟩

@[fun_prop] theorem C.eq (h : C f) (k : C f') : Checks fun x => f x = f' x :=
  (h.pair k).test (Primrec.eq (α := A)).computablePred

structure Over (r : X → Y) : Prop where
  run : C fun x => input (r x)
  keep : ∀ x v, knows x v → knows (r x) v

theorem Over.id : Over (fun x : X => x) := ⟨C.input,fun _ _ h => h⟩

theorem Over.comp {W : Type} [Context W] {u : W → X} (h : Over r) (g : Over u) :
    Over (fun w => r (u w)) :=
  ⟨h.run.via (r := u) g.run,fun _ _ e => h.keep _ _ (g.keep _ _ e)⟩

theorem C.restrict {u : Y → A} (h : C u) (e : Over r) : C fun x => u (r x) :=
  h.via (r := r) e.run

end SwitchingUES.Supplement.Uniform
