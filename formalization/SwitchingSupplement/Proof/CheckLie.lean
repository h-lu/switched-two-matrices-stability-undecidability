module

public import SwitchingSupplement.Proof.LieTest

/-! Decision of the Lie condition for all parameters of each trial pair, by uniform real quantifier elimination. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.LieTest


open SwitchingUES.Supplement.Uniform

variable {X : Type} [Context X] {p n : X → ℕ} {F : ∀ x, Probe (n x)}
  {B C : ∀ x, Mat (n x) ℝ}

theorem cells (h : Uniform.C n) : Uniform.Listed fun x => Cell (n x) :=
  (Uniform.Listed.fin h).prod (.fin h)

theorem cFix (h : Uniform.C n) (hf : AV F) (hb : AV fun x => flatten (B x)) :
    Test fun x => fixes (F x) (B x) := by
  apply (cells h).every
  apply Al.eq _ hb
  apply ((cells h).via base).add
  exact (hf.get (base.comp base) ((index.restrict base).tuple index)).mul (hb.get (base.comp base) index)

theorem cMul (h : Uniform.C n) (hb : AV fun x => flatten (B x)) (hc : AV fun x => flatten (C x)) :
    AV fun x => flatten (B x * C x) := by
  have b := base (I := fun x => Cell (n x))
  have i := index (I := fun x => Cell (n x))
  have f := base (I := fun z : Σ x, Cell (n x) => Fin (n z.1))
  have j := index (I := fun z : Σ x, Cell (n x) => Fin (n z.1))
  apply (Uniform.Listed.fin (h.restrict b)).add
  exact (hb.get (b.comp f) ((i.left.restrict f).tuple j)).mul
    (hc.get (b.comp f) (j.tuple (i.right.restrict f)))

theorem cCloses (h : Uniform.C n) (hf : AV F) : Test fun x => closes (F x) := by
  let I (x) := Cell (n x)
  apply (cells h).allReal
  apply (cells (h.restrict src)).allReal
  have a := src (I := I)
  have b := src (I := fun z : Block I => I z.src)
  have hn := h.restrict (a.comp b)
  have f := hf.via (a.comp b)
  let A (z : Block (fun z : Block I => I z.src)) := sq z.src.val
  let D (z : Block (fun z : Block I => I z.src)) := sq z.val
  have u : AV fun z => flatten (A z) := (AV.read (I := I)).via b
  have w : AV fun z => flatten (D z) := AV.read
  exact (cFix hn f u).imp ((cFix hn f w).imp (cFix hn f
    (B := fun z => A z * D z - D z * A z) (Al.sub (cMul hn u w) (cMul hn w u))))

theorem cComplete (h : Uniform.C n) {A : ∀ x, Family 2 (n x)}
    (a : AV (fun z : Σ _ : X, Fin 2 => flatten (A z.1 z.2))) :
    Test fun x => complete (A x) := by
  apply ((cells h).prod (cells h)).allReal
  let I (x) := Cell (n x) × Cell (n x)
  have u := src (I := I)
  have f := AV.read (I := I)
  apply (cCloses (h.restrict u) f).imp
  apply Test.imp
  · apply (Uniform.Listed.fixed (X := Block I) (Fin 2)).every
    exact cFix (h.restrict (u.comp base)) (f.via base) (a.via ((u.comp base).extend index))
  apply (cells (h.restrict u)).allReal
  have w := src (I := fun z : Block I => Cell (n z.src))
  exact cFix (h.restrict (u.comp w)) (f.via w) (B := fun z => sq z.val) AV.read

theorem cAll [Ground X] {A : (x : X) → Point (p x) → Family 2 (n x)}
    (hp : Uniform.C p) (h : FamilyCode n A) :
    Checks fun x => ∀ s ∈ cube (p x), Generates (A x s) := by
  apply Test.done
  apply (Uniform.Listed.fin hp).allReal
  apply (checkCube (hp.restrict src) AV.read).imp
  simp_rw [iff_complete]
  apply cComplete (h.count.restrict src)
  have b := base (I := fun _ : Block (fun x => Fin (p x)) => Fin 2)
  exact h.eval ((src.comp b).comp base) (AV.read.via (b.comp base))
    (index.restrict base) index.left index.right

end SwitchingUES.Supplement.LieTest
