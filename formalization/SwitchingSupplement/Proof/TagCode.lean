module

public import SwitchingSupplement.Proof.Fabric
public import SwitchingSupplement.Proof.PairCode

/-! Uniform rational computation of the damped endpoints on the chosen numbering. In particular the transpose uses the same rows, tested on basis states. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Pencils Tag Dynamics

variable {X Y : Type} [Context X] [Context Y] {r : Y → X} {I O : X → Type}
  [∀ x, Named (I x)] [∀ x, Named (O x)] {v : X → ℝ}
  {S : ∀ x, Body (I x) (O x)} {ω : ∀ x, Z (O x) → ℚ}

theorem AV.prod {z : ∀ x, I x × O x → ℝ}
    (h : AV (fun u : Σ x, I x => fun j => z u.1 (u.2,j))) : AV z :=
  h.get (base.extend index.left) index.right

theorem tagList (h : Listed O) : Listed fun x => Z (O x) :=
  (Listed.fixed Unit).sum ((Listed.fixed Unit).sum h)

theorem fullList (h : Listed I) (l : Listed O) : Listed fun x => Full (I x) (O x) :=
  h.sum ((Listed.fixed Unit).sum ((Listed.fixed Unit).sum ((tagList l).prod (.fixed Bool))))

structure Wire (S : ∀ x, Body (I x) (O x)) (v : X → ℝ) : Prop where
  k : ∀ {y : ∀ x, Vec (I x)}, AV y → AV fun x => (S x).K (v x) (y x)
  c : Reads fun x => (S x).C (v x)

variable [∀ x, Fintype (O x)] {y : ∀ x, Vec (Full (I x) (O x))}

theorem cSigma (l : Listed O) : C fun x => σ (O x) := (tagList l).card.qNat.qInv

theorem cPull (l : Listed O) (h : Wire S v) (hy : AV y) :
    AV fun x => pull (S x) (v x) (y x) := by
  apply (l.via (base (I := I))).add
  exact Al.mul (h.c.act base (AV.pin index))
    (hy.get (base.comp base) (index.inr.inr.tuple (M.const true)).inr.inr.inr)

omit [∀ x, Fintype (O x)] in
theorem cRow (h : Wire S v) (hy : AV y) :
    AV fun x j => Tag.row (S x) (v x) j (y x) := by
  apply AV.sum
  · exact Al.zero
  apply AV.sum
  · exact ((hy.use (M.const ()).inl.inr).via base)
  exact h.c.act (y := fun x => y x ∘ orig) Over.id (hy.get base index.inl)

theorem cDamped (l : Listed O) (h : Wire S v) (hv : Al v) (hw : RV ω) (hy : AV y) :
    AV fun x => damped (S x) (ω x) (v x) (y x) := by
  have origY : AV fun x => y x ∘ orig := hy.get base index.inl
  apply AV.sum
  · exact Al.sub (h.k origY) (cPull l h hy)
  have a := hy.use (((M.const ()).inl.inr).tuple (M.const true)).inr.inr.inr
  apply AV.sum
  · exact (a.neg.via base)
  have hsum := (tagList l).add (v := fun x j => y x (f j))
    (hy.get base (index.tuple (M.const false)).inr.inr.inr)
  apply AV.sum
  · exact (((hy.use (M.const ()).inl.inr.inr).neg.sub ((Al.rat (cSigma l)).mul hsum)).via base)
  have b := base (I := fun x => Z (O x) × Bool)
  have j := index (I := fun x => Z (O x) × Bool)
  have c := (cRow h hy).get b j.left
  have d := hy.get b (j.left.tuple (M.const false)).inr.inr.inr
  have g := hy.get b (j.left.tuple (M.const true)).inr.inr.inr
  have k := ((Al.ofNat 2).mul (hv.via b)).mul (Al.rat (hw.get b j.left))
  have y₀ := hy.get b (M.const ()).inl.inr.inr
  exact Al.choose j.right.bool ((c.sub g).sub (k.mul d))
    ((((Al.rat (cSigma l)).via b).mul y₀).sub d |>.add (k.mul g))

variable {p : X → ℕ} {U : ∀ x, Point (p x) → Body (I x) (O x)}

structure CircuitCode (U : ∀ x, Point (p x) → Body (I x) (O x)) : Prop where
  out : Listed O
  wire : ∀ {Y : Type} [Context Y] {r : Y → X} {s : ∀ y, Point (p (r y))} {v : Y → ℝ},
    Over r → AV s → Al v → Wire (fun y => U (r y) (s y)) v

theorem CircuitCode.coded (a : CircuitCode U) (N : Numbering (fun x => Full (I x) (O x)))
    (hw : RV ω) :
    FamilyCode N.size (fun x => family (N.e x) (fun s => damped (U x s) (ω x))) := by
  refine ⟨N.count,?_⟩
  intro Y _ r s j e b hr hs hj he hb
  exact (cDamped (a.out.via hr) (a.wire hr hs (endpoint hj)) (endpoint hj) (hw.via hr)
    (AV.pin (N.inv hr hb))).use (N.inv hr he)

end SwitchingUES.Supplement.Uniform
