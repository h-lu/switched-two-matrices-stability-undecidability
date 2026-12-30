module

public import SwitchingSupplement.Proof.Simulate

/-! Uniform row algorithms for the actual detector, including the full permutation symmetry test. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform
open scoped Classical

variable {X : Type} [Context X] {n m r d : X → ℕ}

theorem multiplicity {I : X → Type} [∀ x, Named (I x)] {a : ∀ x, Tuple (m x) (I x)}
    {i : ∀ x, I x} (h : C m) (ha : M a) (hi : M i) :
    C fun x => ((Tensors.index (a x) (i x):ℕ):ℚ) := by
  have b : C (fun x => ∑ l, if a x l = i x then (1:ℚ) else 0) :=
    (Uniform.Listed.fin h).sumQ (v := fun x l => if a x l = i x then 1 else 0)
      ((((ha.restrict Uniform.base).entry Uniform.index).eq (hi.restrict Uniform.base)).choose
        (C.const _) (C.const _))
  exact b.congr fun x => by
    simp [Tensors.index,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem same_index {I : X → Type} [∀ x, Named (I x)] {a b : ∀ x, Tuple (m x) (I x)}
    (h : C m) (l : Uniform.Listed I) (ha : M a) (hb : M b) :
    Checks fun x => Tensors.index (a x) = Tensors.index (b x) := by
  have e := l.all (p := fun x i => ((Tensors.index (a x) i:ℕ):ℚ) = (Tensors.index (b x) i:ℕ))
    ((multiplicity (h.restrict Uniform.base) (ha.restrict Uniform.base) Uniform.index).eq
      (multiplicity (h.restrict Uniform.base) (hb.restrict Uniform.base) Uniform.index))
  exact e.congr fun _ => by simp [DFunLike.ext_iff]

theorem cg (h : C m) : C fun x => grade (m x) := h.natSucc.natSucc.natSucc

theorem readSym (hn : C n) (hm : C m) :
    Reads fun x => symRow (n := n x) (m := m x) := by
  constructor
  intro Y _ r y hr hy
  have a := Uniform.index (I := fun z => Space (n (r z)) (m (r z)) × Space (n (r z)) (m (r z)))
  have b := hr.comp (Uniform.base (I := fun z => Space (n (r z)) (m (r z)) × Space (n (r z)) (m (r z))))
  exact Al.choose (same_index ((cg hm).restrict b) (Harmonic.grid (hn.restrict b)) a.left a.right)
    ((hy.get Uniform.base a.left).sub (hy.get Uniform.base a.right)) Al.zero

theorem readTests {W : (x : X) → TestRows (GridIx (n x)) (m x+1) (r x)}
    (hn : C n) (hm : C m) (hw : RowTable W) :
    Reads fun x => output (W x) := by
  apply (readSym hn hm).add
  apply (readEven hm.natSucc.natSucc).add
  constructor
  intro Y _ u y hu hy
  let F (z : Y) := GridIx (n (u z)) × GridIx (n (u z)) × Fin (r (u z))
  have b := hu.comp (Uniform.base (I := F))
  have j := Uniform.index (I := F)
  apply ((hw.via b).row j.right.right).act
    (((Harmonic.grid hn).power hm.natSucc).via b)
  exact hy.get (Uniform.base.comp Uniform.base)
    ((j.left.restrict Uniform.base).cons ((j.right.left.restrict Uniform.base).cons Uniform.index))

namespace Design
variable (H : Design)

theorem listI : Uniform.Listed H.I :=
  (Harmonic.grid H.D.tuned.count).power (cg H.cm)

theorem listJ : Uniform.Listed H.J :=
  (Uniform.Listed.fin H.D.tuned.count).prod (.fixed Bool)

theorem listO : Uniform.Listed H.O := by
  have l := Harmonic.grid H.D.tuned.count
  exact (H.listI.prod H.listI).sum (H.listI.sum (l.prod (l.prod (.fin H.cr))))

theorem cK : Op fun d => (H.detector d).K :=
  (gridOp H.D.tuned.count H.D.tuned.freq).tensor (cg H.cm)

theorem cC : Reads fun d => (H.detector d).C :=
  readTests H.D.tuned.count H.cm H.cw

theorem cKey : M fun d => (H.detector d).key :=
  M.ofFn (cg H.cm) cBase

variable {x : (z : X) → Vec (H.I (d z))} {i : ∀ z, Fin (d z+1)}

theorem cFreq (hd : C d) (hi : M i) :
    Al fun z => ((H.detector (d z)).freq (i z) : ℝ) := by
  simpa [detector,machine] using Al.nat
    ((H.D.tuned.freq.via hd.over).get (tapAxis H.D hi))

theorem cP (hd : C d) (hx : AV x) :
    AV fun z => (H.detector (d z)).P (x z) :=
  hx.get Uniform.base ((Uniform.index.some.some.tuple M.none).cons
    (M.ofFn (H.cm.natSucc.natSucc.restrict (hd.over.comp Uniform.base)) cBase))

theorem cZ (hd : C d) (hx : AV x) :
    Al fun z => (H.detector (d z)).Z (x z) :=
  hx.use ((M.none.some.tuple M.none).cons
    (M.ofFn (H.cm.natSucc.natSucc.restrict hd.over) cBase))

theorem cTaps (hd : C d) (hx : AV x) :
    AV fun z b => act (H.R (d z) b) (x z) := (H.ct.reads H.listI).act hd.over hx

theorem cD (hd : C d) (hx : AV x) (hi : M i) :
    Al fun z => (H.detector (d z)).d (i z) (x z) :=
  (H.cTaps hd hx).use hi.some.inl

theorem cD₀ (hd : C d) (hx : AV x) : Al fun z => (H.detector (d z)).d₀ (x z) :=
  (H.cTaps hd hx).use M.none.inl

theorem cR (hd : C d) (hx : AV x) (hi : M i) :
    AV fun z => (H.detector (d z)).R (i z) (x z) :=
  (H.cTaps hd hx).get Uniform.base ((hi.restrict Uniform.base).tuple Uniform.index).inr

theorem cE (hd : C d) (hx : AV x) (hi : M i) :
    AV fun z => (H.detector (d z)).E (i z) (x z) := by
  have j := Uniform.index (I := fun z => H.J (d z))
  exact Al.choose (j.left.eq ((tapAxis H.D hi).restrict Uniform.base))
    ((H.cR hd hx hi).get Uniform.base j.right) Al.zero

end Design

end SwitchingUES.Supplement.Lift
