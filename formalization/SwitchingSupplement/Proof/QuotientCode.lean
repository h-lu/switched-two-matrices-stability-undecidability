module

public import SwitchingSupplement.Proof.LiftPair
public import SwitchingSupplement.Proof.Masters

/-! Uniform symbolic evaluation of the projection, right inverse and adjusted pairs of variable dimensions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open SwitchingUES.Supplement.Uniform FeedbackProof FeedbackProof.Eff
variable {X Y : Type} [Context X] [Context Y] {p n l d : X → ℕ} {r : Y → X}
  {P T : ∀ x, Rect (n x) (l x) ℝ} {R : ∀ x, Rect (l x) (d x) ℝ}

def MC (A : ∀ x, Rect (n x) (l x) ℝ) :=
  AV (fun x (ij : Fin (n x) × Fin (l x)) => A x ij.1 ij.2)

theorem MC.entry (a : MC P) (h : Over r) {i : ∀ y, Fin (n (r y))} {j : ∀ y, Fin (l (r y))}
    (b : M i) (c : M j) : Al fun y => P (r y) (i y) (j y) :=
  AV.get a h (b.tuple c)

theorem MC.via (a : MC P) (h : Over r) : MC fun y => P (r y) := a.entry (h.comp base) index.left index.right

theorem MC.mul (a : MC P) (b : MC R) (h : C l) : MC fun x => P x * R x := by
  have u := base (I := fun x => Fin (n x) × Fin (d x))
  have j := index (I := fun x => Fin (n x) × Fin (d x))
  have v := base (I := fun z : Σ x, Fin (n x) × Fin (d x) => Fin (l z.1))
  have i := index (I := fun z : Σ x, Fin (n x) × Fin (d x) => Fin (l z.1))
  unfold MC AV
  simp only [Matrix.mul_apply]
  apply (Uniform.Listed.fin (h.restrict u)).add
  exact (a.entry (u.comp v) (j.left.restrict v) i).mul (b.entry (u.comp v) i (j.right.restrict v))

theorem MC.sub (a : MC P) (b : MC T) : MC fun x => P x - T x := Al.sub a b
theorem MC.add (a : MC P) (b : MC T) : MC fun x => P x + T x := Al.add a b

variable {A : ∀ x, Point (p x) → Family 2 (n x)}
  {B : ∀ x, Fin 2 → Mat (l x) ℚ} {V : ∀ x, Rect (n x) (l x) ℚ}
  {W : ∀ x, Rect (l x) (n x) ℚ}

structure DataCode (V : ∀ x, Rect (n x) (l x) ℚ) (W : ∀ x, Rect (l x) (n x) ℚ)
    (B : ∀ x, Fin 2 → Mat (l x) ℚ) : Prop where
  count : C l
  proj : MC fun x => castM (V x)
  right : MC fun x => castM (W x)
  modes : ∀ {Y : Type} [Context Y] {r : Y → X} {j : Y → Fin 2},
    Over r → M j → MC fun y => castF (B (r y)) (j y)

theorem cAdjust (c : FamilyCode n A) (a : DataCode V W B) :
    FamilyCode l (fun x s => adjust (castM (V x)) (castM (W x)) (castF (B x)) (A x s)) := by
  refine ⟨a.count,?_⟩
  intro Y _ r s j i u hr hs hj hi hu
  have g : MC fun y => A (r y) (s y) (j y) :=
    c.eval (hr.comp base) (hs.via base) (hj.restrict base) index.left index.right
  have b := a.modes hr hj
  have v := a.proj.via hr
  have e := c.count.restrict hr
  exact (b.add ((a.right.via hr).mul ((g.mul v e).sub (v.mul b (a.count.restrict hr))) e)).entry
    Over.id hi hu

theorem cStrict [Ground X] (hp : C p) (h : FamilyCode n A) :
    Checks fun x => ∀ s ∈ cube (p x), StrictMetzler (A x s) := by
  apply Test.done
  apply (Uniform.Listed.fin hp).allReal
  apply (checkCube (hp.restrict src) AV.read).imp
  let I (x) := Fin (p x)
  have b := base (I := fun _ : Block I => Fin 2)
  have c := src (I := I)
  apply (Uniform.Listed.fixed (X := Block I) (Fin 2)).every
  have u := c.comp b
  have w := base (I := fun z : Σ _ : Block I, Fin 2 => Fin (n z.1.src))
  apply (Uniform.Listed.fin (h.count.restrict u)).every
  apply (Uniform.Listed.fin (h.count.restrict (u.comp w))).every
  apply ((index.restrict base).eq index).not.test.imp
  exact Al.zero.lt (h.eval ((u.comp w).comp base) (AV.read.via ((b.comp w).comp base))
    (index.restrict (w.comp base)) (index.restrict base) index)


variable {k : ∀ x, Fin (n x)}

theorem cRow [Ground X] (a : DataCode V W B) (h : M k) :
    Checks fun x => ∀ j, castM (V x) (k x) j = 1 := by
  apply Test.done
  apply (Uniform.Listed.fin a.count).every
  exact (a.proj.entry base (h.restrict base) index).eq Al.one

theorem cInverse [Ground X] (a : DataCode V W B) (h : C n) :
    Checks fun x => castM (V x) * castM (W x) = 1 := by
  have z := a.proj.mul a.right a.count
  simp_rw [← Matrix.ext_iff]
  apply Test.done
  apply (Uniform.Listed.fin h).every
  apply (Uniform.Listed.fin (h.restrict base)).every
  simp only [Matrix.one_apply]
  exact (z.entry (base.comp base) (index.restrict base) index).eq
    (Al.choose ((index.restrict base).eq index) Al.one Al.zero)

theorem cSuitable [Ground X] {ξ : X → ℚ} (c : C ξ)
    {H : ∀ x, ℚ → Point (p x) → Family 2 (n x)}
    (h : FamilyCode n (fun x => H x (ξ x))) (hp : C p) (u : M k) (a : DataCode V W B) :
    Checks fun x => Suitable (k x) (H x) (ξ x) (V x) (W x) (B x) := by
  apply ((((C.const 0).qLt c).and (c.qLe (C.const 1))).and ((cRow a u).and
    ((cInverse a h.count).and (cStrict hp (cAdjust h a))))).congr
  exact fun x => ⟨fun e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩,
    fun e => ⟨e.scale,e.row,e.inverse,e.strict⟩⟩

end SwitchingUES.Supplement.Positive
