module

public import SwitchingSupplement.Proof.Operators
public import SwitchingSupplement.Proof.Substitute

/-! Computing the exact binary data of a rational affine pair from its action at zero and the parameter basis vectors. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open Pencils FeedbackProof FeedbackProof.Eff

variable {X Y : Type} [Context X] [Context Y] {p : X → ℕ} {n : X → ℕ} {r : Y → X}
  {P : (x : X) → Pair (p x)}

/-- Allows arbitrary further finite indices and real blocks, for use with the uniform search tests. -/
structure FamilyCode (n : X → ℕ) (A : (x : X) → Point (p x) → Family 2 (n x)) : Prop where
  count : C n
  eval : ∀ {Y : Type} [Context Y] {r : Y → X} {s : (y : Y) → Point (p (r y))}
    {j : Y → Fin 2} {a b : (y : Y) → Fin (n (r y))}, Over r → AV s → M j → M a → M b →
    Al fun y => A (r y) (s y) (j y) (a y) (b y)

abbrev PairCode (P : (x : X) → Pair (p x)) :=
  FamilyCode (fun x => (P x).order) (fun x => (P x).eval)

theorem AV.zero {I : X → Type} [∀ x, Named (I x)] : AV (fun x => (0 : Vec (I x))) := Al.zero

theorem cRows {A : ∀ x, Mat (n x) ℚ} (h : C n)
    (f : ∀ {Y : Type} [Context Y] {r : Y → X} {a b : (y : Y) → Fin (n (r y))},
      Over r → M a → M b → Al fun y => (A (r y) (a y) (b y):ℝ)) [Ground X] :
    C fun x => rowsOf (A x) := by
  apply C.ofFn h
  apply C.ofFn (h.restrict base)
  exact (f (base.comp base) (index.restrict base) index).down

theorem cBits [Ground X] (hp : C p) (h : PairCode P) : C fun x => (P x).bits := by
  have a : C (fun x => rowsOf (P x).first) := by
    apply cRows h.count
    intro Y _ r i j hr hi hj
    exact h.eval (s := fun _ => 0) hr AV.zero (M.const 0) hi hj
  have c : C (fun x => rowsOf ((P x).second.map Aff.bias)) := by
    apply cRows h.count
    intro Y _ r i j hr hi hj
    apply (h.eval (s := fun _ => 0) hr AV.zero (M.const 1) hi hj).congr
    intro y
    simp [Pair.eval,Aff.eval]
  have d : C (fun x => List.ofFn fun i => rowsOf ((P x).second.map (fun f => f.slope i))) := by
    apply C.ofFn hp
    apply cRows (h.count.restrict base)
    intro Y _ r i j hr hi hj
    have u := base (I := fun x => Fin (p x))
    apply ((h.eval (u.comp hr) (AV.pin (index.restrict hr)) (M.const 1) hi hj).sub
      (h.eval (s := fun _ => 0) (u.comp hr) AV.zero (M.const 1) hi hj)).congr
    intro y
    simp [Pair.eval,Aff.eval,pin,mul_ite]
  exact (((hp.natAdd (C.const 2)).pair (h.count.pair (a.cons (c.cons d)))).lift
    compSerialize).congr fun x => Pair.serialize _

theorem checkCube {s : ∀ x, Point (p x)} (hp : C p) (hs : AV s) :
    Test fun x => s x ∈ cube (p x) := by
  have b := (Listed.fin hp).every (p := fun x i => 0 ≤ s x i ∧ s x i ≤ 1)
    ((Al.zero.le hs).and (Al.le hs Al.one))
  exact b.congr fun _ => ⟨fun a => ⟨fun i => (a i).1,fun i => (a i).2⟩,
    fun a i => ⟨a.1 i,a.2 i⟩⟩

end SwitchingUES.Supplement.Uniform
