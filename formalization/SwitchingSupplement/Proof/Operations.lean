module

public import SwitchingSupplement.Proof.Contexts

/-! Closure rules for uniform computations with variable finite tables. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable
variable {X : Type} [Context X] {A B : Type} [Primcodable A] [Primcodable B]
  {a b : X → ℕ} {q r : X → ℚ} {t : X → A} {u : X → B} {m : X → A × B}
  {l k : X → List A}

@[fun_prop] theorem C.natAdd (h : C a) (g : C b) : C fun x => a x + b x :=
  h.lift₂ g (Eff.natAdd fst snd)

@[fun_prop] theorem C.natSub (h : C a) (g : C b) : C fun x => a x - b x :=
  h.lift₂ g (Eff.natSub fst snd)

@[fun_prop] theorem C.natMul (h : C a) (g : C b) : C fun x => a x * b x :=
  h.lift₂ g (Eff.natMul fst snd)

@[fun_prop] theorem C.qAdd (h : C q) (g : C r) : C fun x => q x + r x :=
  h.lift₂ g (Eff.qAdd fst snd)

@[fun_prop] theorem C.qMul (h : C q) (g : C r) : C fun x => q x * r x :=
  h.lift₂ g (Eff.qMul fst snd)

@[fun_prop] theorem C.qDiv (h : C q) (g : C r) : C fun x => q x / r x :=
  h.lift₂ g (Eff.qDiv fst snd)

@[fun_prop] theorem C.qPow (h : C q) (g : C b) : C fun x => q x ^ b x :=
  h.lift₂ g (Eff.qPow fst snd)

@[fun_prop] theorem C.qLt (h : C q) (g : C r) : Checks fun x => q x < r x :=
  (h.pair g).test (Eff.qLt fst snd)

@[fun_prop] theorem C.qLe (h : C q) (g : C r) : Checks fun x => q x ≤ r x :=
  (h.pair g).test (Eff.qLe fst snd)

@[fun_prop] theorem C.qNat (h : C a) : C fun x => (a x:ℚ) := h.lift (Eff.qNat Computable.id)
@[fun_prop] theorem C.qInv (h : C q) : C fun x => (q x)⁻¹ := h.lift (Eff.qInv Computable.id)
@[fun_prop] theorem C.join (h : C a) (g : C b) : C fun x => Nat.pair (a x) (b x) :=
  h.lift₂ g Primrec₂.natPair.to_comp
@[fun_prop] theorem C.unpair (h : C a) : C fun x => Nat.unpair (a x) := h.lift Computable.unpair
@[fun_prop] theorem C.fst (h : C m) : C fun x => (m x).1 := h.lift Computable.fst
@[fun_prop] theorem C.snd (h : C m) : C fun x => (m x).2 := h.lift Computable.snd
@[fun_prop] theorem C.code (h : C t) : C fun x => Encodable.encode (t x) := h.lift Computable.encode
@[fun_prop] theorem C.range (h : C a) : C fun x => List.range (a x) := h.lift (listRange Computable.id)
@[fun_prop] theorem C.length (h : C l) : C fun x => (l x).length := h.lift (len Computable.id)
@[fun_prop] theorem C.cons (h : C t) (g : C l) : C fun x => t x :: l x :=
  h.lift₂ g Primrec.list_cons.to_comp
@[fun_prop] theorem C.append (h : C l) (g : C k) : C fun x => l x ++ k x :=
  h.lift₂ g (Eff.append Computable.fst Computable.snd)
@[fun_prop] theorem C.flatten {z : X → List (List A)} (h : C z) :
    C fun x => (z x).flatten := h.lift (Eff.flatten Computable.id)
@[fun_prop] theorem C.get (h : C l) (g : C a) : C fun x => (l x)[a x]? :=
  h.lift₂ g Primrec.list_getElem?.to_comp
@[fun_prop] theorem C.getD {v : X → Option A} (h : C v) (g : C t) :
    C fun x => (v x).getD (t x) := h.lift₂ g Primrec.option_getD.to_comp
@[fun_prop] theorem C.idxOf [DecidableEq A] (h : C t) (g : C l) :
    C fun x => (l x).idxOf (t x) := h.lift₂ g Primrec.list_idxOf.to_comp
@[fun_prop] theorem C.natSucc (h : C a) : C fun x => (a x).succ := h.lift Computable.succ

end SwitchingUES.Supplement.Uniform
