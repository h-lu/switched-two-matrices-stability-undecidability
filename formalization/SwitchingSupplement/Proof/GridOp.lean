module

public import SwitchingSupplement.Proof.Operators
public import SwitchingSupplement.Proof.ChooseBank

/-! Algorithms for the skew grid pencil, marked coordinates and tensor power values. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Pencils Tensors Waves FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {X : Type} [Context X] {n m : X → ℕ} {U : (x : X) → Bank (n x)}
  {y : (x : X) → Vec (Ax (n x))} {z v : X → ℝ}

theorem obs (hn : C n) (hy : AV y) : Al fun x => (U x).chain.obs (y x) :=
  ((Uniform.Listed.fin hn).add (v := fun x i => y x (i,false))
    (hy.get Uniform.base (Uniform.index.tuple (M.const false)))).congr fun _ => (Bank.obs_eq ..).symm

theorem rot (h : Freq U) (hy : AV y) {i : (x : X) → Ax (n x)} (hi : M i) :
    Al fun x => (U x).chain.A (y x) (i x) := by
  have c := Al.nat (h.get hi.left)
  exact Al.choose hi.right.bool
    (c.mul (hy.use (hi.left.tuple (M.const false))))
    (c.mul (hy.use (hi.left.tuple (M.const true)))).neg

theorem drive (h : Freq U) (hy : AV y) (hz : Al z) (hv : Al v)
    {i : (x : X) → Ax (n x)} (hi : M i) :
    Al fun x => (U x).chain.drive (v x) (y x) (z x) (i x) :=
  (rot h hy hi).add (hv.mul ((Al.rat (hi.right.bool.choose (C.const 0) (C.const 1))).mul hz))

theorem leftOp (hn : C n) (h : Freq U) : Op fun x => (U x).left := by
  constructor
  intro Y _ r v y hr hv hy
  have u : AV fun z => y z ∘ cell := hy.get Uniform.base Uniform.index.some.some
  apply AV.option Al.zero
  refine AV.option (hv.mul (obs (U := fun z => U (r z)) (hn.restrict hr) u)).neg ?_
  exact drive (h.via (hr.comp Uniform.base)) (u.via Uniform.base)
    ((hy.use M.none.some).via Uniform.base) (hv.via Uniform.base) Uniform.index

theorem tickOp : Op (fun _ : X => tick) := by
  constructor
  intro Y _ r v y hr hv hy
  apply AV.option Al.zero
  exact Al.choose Uniform.index.bool
    ((hy.use (M.const (some false))).via Uniform.base)
    ((hy.use (M.const (some true))).neg.via Uniform.base)

theorem gridOp (hn : C n) (h : Freq U) : Op fun x => (U x).grid := by
  constructor
  intro Y _ r v y hr hv hy
  have b := Uniform.base (I := fun z => GridIx (n (r z)))
  have u := Uniform.index (I := fun z => GridIx (n (r z)))
  have k : AV (fun z : Σ t, GridIx (n (r t)) => fun a => y z.1 (a,z.2.2)) :=
    hy.get (b.comp Uniform.base) (Uniform.index.tuple (u.right.restrict Uniform.base))
  have l : AV (fun z : Σ t, GridIx (n (r t)) => fun j => y z.1 (z.2.1,j)) :=
    hy.get (b.comp Uniform.base) ((u.left.restrict Uniform.base).tuple Uniform.index)
  exact (((leftOp hn h).act (hr.comp b) (hv.via b) k).use u.left).add
    ((tickOp.act b (hv.via b) l).use u.right)

theorem cSigns {i : (x : X) → GridIx (n x)} (h : M i) : C fun x => signs (i x) :=
  C.option h.right (C.const 1) (f := fun _ _ => -1) (C.const _)

theorem cBase : M (fun x => Waves.base (n := n x)) := M.none.tuple M.none

theorem cFlip {w : (x : X) → Tuple (m x) (GridIx (n x))} (hm : C m) (hw : M w) :
    Al fun x => (flipSign signs (w x):ℝ) := by
  simp only [flipSign,Rat.cast_prod]
  apply (Uniform.Listed.fin hm).mul
  exact Al.rat (cSigns ((hw.restrict Uniform.base).entry Uniform.index))

variable {I : X → Type} [∀ x, Named (I x)]

theorem cPower {x : (z : X) → Vec (I z)} (hm : C m) (h : AV x) :
    AV fun z => Tensors.power (m z) (x z) := by
  have b := Uniform.base (I := fun z => Tuple (m z) (I z))
  apply (Uniform.Listed.fin (hm.restrict b)).mul
  exact h.get (b.comp Uniform.base) ((Uniform.index.restrict Uniform.base).entry Uniform.index)

theorem cPure {x : (z : X) → I z → ℂ} (hm : C m) (h : ZV x) :
    ZV fun z => Lift.pureVec (m z) (x z) := by
  have b := Uniform.base (I := fun z => Tuple (m z) (I z))
  apply (Uniform.Listed.fin (hm.restrict b)).zmul
  exact h.get (b.comp Uniform.base) ((Uniform.index.restrict Uniform.base).entry Uniform.index)

end SwitchingUES.Supplement.Harmonic
