module

public import SwitchingSupplement.Proof.Observation
public import SwitchingSupplement.Proof.AtZero
public import SwitchingSupplement.Proof.Branches
public import SwitchingSupplement.Proof.Tuples

/-! Uniform evaluation of a pencil and a finite family of output rows. Use these algorithms at basis vectors to semidecide absence of undamped motions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open scoped Classical
open Pencils Dynamics FeedbackProof FeedbackProof.Eff

variable {X Y : Type} [Context X] [Context Y] {I J : X → Type} [∀ x, Named (I x)]
  [∀ x, Named (J x)] {A : (x : X) → FieldOp (I x)}
  {F : (x : X) → J x → Vec (I x) → ℝ} {r : Y → X}

structure Op (A : (x : X) → FieldOp (I x)) : Prop where
  act : ∀ {Y : Type} [Context Y] {r : Y → X} {v : Y → ℝ} {y : (z : Y) → Vec (I (r z))},
    Over r → Al v → AV y → AV (fun z => A (r z) (v z) (y z))

structure Reads (F : (x : X) → J x → Vec (I x) → ℝ) : Prop where
  act : ∀ {Y : Type} [Context Y] {r : Y → X} {y : (z : Y) → Vec (I (r z))},
    Over r → AV y → AV (fun z j => F (r z) j (y z))

theorem Reads.via (h : Reads F) (u : Over r) : Reads fun z => F (r z) :=
  ⟨fun a b => h.act (u.comp a) b⟩

theorem AV.pin {i : ∀ x, I x} (hi : M i) : AV fun x => Pencils.pin (i x) :=
  Al.choose (index.eq (hi.restrict base)) Al.one Al.zero

theorem Reads.add {K : X → Type} [∀ x, Named (K x)]
    {G : (x : X) → K x → Vec (I x) → ℝ} (h : Reads F) (g : Reads G) :
    Reads fun x => Sum.elim (F x) (G x) :=
  ⟨fun r a => AV.sum (h.act r a) (g.act r a)⟩

theorem Op.tensor (h : Op A) {m : X → ℕ} (hm : C m) :
    Op fun x => Tensors.tensor (A x) (m x) := by
  constructor
  intro Y _ r v y hr hv hy
  have a := base (I := fun z => Tensors.Tuple (m (r z)) (I (r z)))
  have b := base (I := fun z : Σ u, Tensors.Tuple (m (r u)) (I (r u)) => Fin (m (r z.1)))
  have s := a.comp b
  apply (Listed.fin (hm.restrict (hr.comp a))).add
  let V (z : Σ w : Σ u, Tensors.Tuple (m (r u)) (I (r u)), Fin (m (r w.1))) (j : I (r z.1.1)) :=
    y z.1.1 (Function.update z.1.2 z.2 j)
  have w := (index (I := fun z => Tensors.Tuple (m (r z)) (I (r z)))).restrict b
  have u : AV V :=
    hy.get (s.comp base) ((w.restrict base).put (hm.restrict ((hr.comp s).comp base))
      (index.restrict base) index)
  exact (h.act (hr.comp s) (hv.via s) u).use (w.entry index)

variable [∀ x, Fintype (J x)]

theorem Reads.adj (h : Reads F) (l : Listed J) {v : (x : X) → Vec (I x)} (hv : AV v) :
    AV fun x => Dynamics.adj (F x) (v x) := by
  have u := base (I := I)
  apply (l.via u).add
  exact Al.mul (h.act u (AV.pin index)) (h.act u (hv.via u))

theorem Op.damp (h : Op A) (g : Reads F) (l : Listed J) :
    Op fun x => Dynamics.damp (A x) (F x) :=
  ⟨fun r v y => Al.sub (h.act r v y) ((g.via r).adj (l.via r) y)⟩

theorem endpoint {i : X → Fin 2} (hi : M i) : Al fun x => ends (i x) :=
  Al.choose (hi.eq (M.const 0)) Al.zero
    (by simpa using Al.rational (X := X) (1/2))

variable [∀ x, Fintype (I x)]

omit [∀ x, Fintype (I x)] in
theorem Op.matrix (h : Op A) (N : Numbering I) :
    Al fun z : Chunk (fun _ => 2) N.size =>
      Dynamics.matrix (N.e z.1) (A z.1) (ends z.2.1) z.2.2.1 z.2.2.2 := by
  have t := index (I := fun x => Fin 2 × Fin (N.size x) × Fin (N.size x))
  exact (h.act base (endpoint t.left) (AV.pin (N.inv base t.right.right))).use
    (N.inv base t.right.left)

theorem observe [Ground X] [∀ x, Nonempty (I x)] (h : Op A) (g : Reads F)
    (l : Listed J) (k : Listed I) (hp : ∀ x, Pencil (A x)) (hf : ∀ x j, Form (F x j))
    (sk : ∀ x r y, ∑ i, y i * A x r y i = 0) :
    Semi fun x => detects (A x) (F x) := by
  obtain ⟨N⟩ := k.number
  have pos (x) : 0 < N.size x := Nat.zero_lt_of_lt (N.e x (Classical.arbitrary (I x))).isLt
  have s := real_stable
    (A := fun x i => Dynamics.matrix (N.e x) (Dynamics.damp (A x) (F x)) (ends i))
    (C.const 2) N.count (fun _ => by decide) pos (Op.matrix (Op.damp h g l) N)
  refine s.congr fun x => ?_
  let _ : NeZero (N.size x) := ⟨(pos x).ne'⟩
  exact (detect_iff (sk x) (hf x)
    (by_matrix _ _ (damp_pencil (hp x) (hf x)))).symm

end SwitchingUES.Supplement.Uniform
