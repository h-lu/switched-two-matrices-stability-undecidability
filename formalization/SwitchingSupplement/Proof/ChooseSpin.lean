module

public import SwitchingSupplement.Proof.Large
public import SwitchingSupplement.Proof.CheckLie
public import SwitchingSupplement.Proof.OutputCode

/-! Effective selection of a rotation scale for every dimension by a terminating search over the exact Lie algebra test. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open Dynamics FeedbackProof FeedbackProof.Eff
open Tag (Full Z damped)

variable {X Y : Type} [Context X] [Context Y] {r : Y → X} {I O : X → Type}
  [∀ x, Named (I x)] [∀ x, Named (O x)]

def Numbering.via (N : Numbering I) (h : Over r) : Numbering (fun y => I (r y)) where
  size y := N.size (r y)
  e y := N.e (r y)
  count := N.count.restrict h
  forward := N.apply (h.comp base) index
  backward := N.inv (h.comp base) index

def tune {V : Type} [Named V] (j : V) : ℚ := (name j + 1 : ℕ)

theorem tunes {V : Type} [Named V] : Tag.Tunes fun j : Z V => (tune j:ℝ) := by
  constructor
  · intro j; unfold tune; positivity
  intro i j h
  apply Named.inj
  simpa [tune] using h

theorem cTimes {m : X → ℕ} (a : C m) : RV fun x => Tag.times (tune (V := Z (O x))) (m x) :=
  (a.restrict base).qNat.qMul index.run.natSucc.qNat

variable {p : X → ℕ} {U : ∀ x, Point (p x) → Body (I x) (O x)}

theorem CircuitCode.restrict (a : CircuitCode U) (h : Over r) : CircuitCode fun y => U (r y) :=
  ⟨a.out.via h,fun u => a.wire (h.comp u)⟩

variable {A B : ℕ → Type} [∀ d, Named (A d)] [∀ d, Named (B d)]
  [∀ d, Fintype (A d)] [∀ d, Fintype (B d)]
  {V : ∀ d, Point (d+1) → Body (A d) (B d)}

theorem select_spin (a : CircuitCode V) (N : Numbering fun d => Full (A d) (B d))
    (p : ∀ d, Pattern (V d))
    (e : ∀ d, ∃ w u P, (V d 0).Balanced w u ∧ (V d 0).Circuit P) :
    ∃ ω : ∀ d, Z (B d) → ℚ, RV ω ∧
      ∀ d, ∀ s ∈ cube (d+1), Generates (family (N.e d) (fun r => damped (V d r) (ω d)) s) := by
  have k := (a.restrict C.dim.over).coded (N.via C.dim.over) (cTimes C.trial)
  have q := (LieTest.cAll C.dim.natSucc k).semi
  let test (d m : ℕ) := ∀ s ∈ cube (d+1), Generates (family (N.e d)
    (fun r => damped (V d r) (Tag.times tune m)) s)
  have ex (d : ℕ) : ∃ m, test d m := by
    obtain ⟨w,u,P,b,c⟩ := e d
    let : NeZero (N.size d) := ⟨(Nat.zero_lt_of_lt (N.e d Tag.hub).isLt).ne'⟩
    exact Tag.chosen (N.e d) (p d) b c tune tunes
  obtain ⟨m,c,s⟩ := Semi.select (p := test) q ex
  exact ⟨fun d => Tag.times tune (m d),cTimes c,s⟩

end SwitchingUES.Supplement.Uniform
