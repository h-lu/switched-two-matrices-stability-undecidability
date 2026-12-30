module

public import SwitchingSupplement.Proof.Tune

/-! The pulse bank as a uniform polynomial family, with its state coordinates and forcing. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Waves Tensors FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {X Y : Type} [Context X] [Context Y] {n k : X → ℕ}
  {B : (x : X) → Setup (n x) (k x)} {p : X → Phase} {r : Y → X}

theorem ax (h : C n) : Uniform.Listed fun x => Ax (n x) :=
  (Uniform.Listed.fin h).prod (.fixed Bool)

theorem slots (h : C k) : Uniform.Listed fun x => Slot (k x) :=
  ((Uniform.Listed.fixed Bool).prod (.fin h)).option

theorem grid (h : C n) : Uniform.Listed fun x => GridIx (n x) :=
  (ax h).option.option.prod (.fixed RightIx)

structure Tuned (B : (x : X) → Setup (n x) (k x)) : Prop where
  count : C n
  arity : C k
  freq : Freq fun x => (B x).U
  eps : C fun x => (B x).S.eps
  eta : C fun x => (B x).S.eta

theorem Tuned.via (h : Tuned B) (hr : Over r) : Tuned fun y => B (r y) :=
  ⟨h.count.restrict hr,h.arity.restrict hr,h.freq.via hr,h.eps.restrict hr,h.eta.restrict hr⟩

theorem tuned {m : X → ℕ} (hn : C n) (hk : C k) (hm : C m)
    (hl : ∀ x, large (n x) (k x)) : Tuned (fun x => family (hl x) (m x)) := by
  refine ⟨hn,hk,?_,C.const _,(hm.qNat.qAdd (C.const 1)).qInv⟩
  have u : C fun x => 2 * (bandSize (n x) + m x + 1) :=
    (C.const 2).natMul ((((C.const 2).natMul hn).natAdd (C.const 6)).natAdd hm).natSucc
  exact (u.restrict Uniform.base).natMul (Uniform.index (I := fun x => Fin (n x))).val.natSucc

theorem Clock.branch {a b : X → Ang} {j : X → ℕ} (h : C n) (g : C j)
    (ha : Clock a) (hb : Clock b) : Clock fun x => branchPoly (n x) (j x) (a x) (b x) :=
  ((Clock.one.add ha).pow h).mul (hb.pow ((C.const 2).natMul g).natSucc)

theorem Tuned.guide (h : Tuned B) : Clock fun x => (B x).S.guidePoly (n x) :=
  (Clock.rat h.eps).add ((Clock.rat (h.eps.qMul h.eta)).mul
    ((Clock.var true).mul ((Clock.var false).pow (((C.const 2).natMul h.count).natAdd (C.const 5)))))

theorem Tuned.column (h : Tuned B) {i : (x : X) → Slot (k x)} (hi : M i) :
    Clock fun x => (B x).S.columnPoly (n x) (i x) := by
  apply Clock.mul
  · apply Clock.rat
    exact C.option hi ((C.const 2).qMul h.eps)
      (f := fun x _ => (B x).S.eps * (B x).S.eta) ((h.eps.qMul h.eta).restrict Uniform.base)
  apply Clock.option hi ((Clock.var true).pow ((C.const 2).natMul h.count).natSucc)
  have w := Uniform.index (I := fun x => Endpoints (k x))
  have c := h.count.restrict (Uniform.base (I := fun x => Endpoints (k x)))
  exact Clock.choose w.left.bool
    (.branch c w.right.val (Clock.var false).neg (Clock.var true).neg)
    (.branch c w.right.val (Clock.var false) (Clock.var true))

variable {a : (x : X) → Slot (k x) → ℂ}

theorem Tuned.thrust (h : Tuned B) (hp : ZV p) (ha : ZV a) :
    AZ fun x => (B x).thrust (p x) (a x) := by
  apply AZ.add ((Clock.force h.count h.freq h.guide).eval hp)
  apply (slots h.arity).zadd
  have r := Uniform.base (I := fun x => Slot (k x))
  exact AZ.mul ha ((Clock.force (h.count.restrict r) (h.freq.via r)
    ((h.via r).column Uniform.index)).eval (hp.via r))

theorem Tuned.coord (h : Tuned B) (hp : ZV p) (ha : ZV a)
    {i : (x : X) → Ax (n x)} (hi : M i) : AZ fun x => (B x).position (p x) (a x) (i x) := by
  apply AZ.add ((Clock.state h.count h.freq h.guide hi).eval hp)
  unfold Matrix.mulVec dotProduct
  apply (slots h.arity).zadd
  have r := Uniform.base (I := fun x => Slot (k x))
  exact AZ.mul ((Clock.state (h.count.restrict r) (h.freq.via r)
    ((h.via r).column Uniform.index) (hi.restrict r)).eval (hp.via r)) ha

theorem Tuned.position (h : Tuned B) (hp : ZV p) (ha : ZV a) :
    ZV fun x => (B x).position (p x) (a x) :=
  (h.via Uniform.base).coord (hp.via Uniform.base) (ha.via Uniform.base) Uniform.index

end SwitchingUES.Supplement.Harmonic
