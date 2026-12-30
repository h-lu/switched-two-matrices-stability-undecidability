module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Computability.Halting
public import Mathlib.Data.Nat.Bits

/-!
# Uniform exponential stability under arbitrary measurable switching

Statement candidate for Theorem A (pp. 1–2) of Haibo Lu, *Undecidability of
uniform exponential stability under continuous-time switching between two
matrices* (29 December 2026). The sole proof hole is intentional.

All time-dependent objects are restricted to the nonnegative half-line.
We use Lebesgue measurability up to null sets and the Euclidean operator
norm. The reductions below output ordinary finite binary descriptions.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open Nat.Partrec (Code)

namespace SwitchingUES

variable {m n : ℕ}

/-- Square matrices of order n. -/
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

/-- Column coordinates. The ambient function-space norm is never used for a state bound. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- An ordered real list, with m modes in dimension n. -/
abbrev Family (m n : ℕ) := Fin m → Mat n ℝ

/-- Lebesgue measure on the time axis. Values at negative times are immaterial. -/
def time : Measure ℝ := volume.restrict (Ici 0)

/-- A listed coefficient follows an arbitrary Lebesgue measurable index signal. -/
def Listed (A : Family m n) (B : ℝ → Mat n ℝ) : Prop :=
  ∃ σ : ℝ → Fin m, AEMeasurable σ time ∧ B =ᵐ[time] A ∘ σ

/-- A measurable matrix law in the full convex hull, up to null sets. -/
def Hull (A : Family m n) (B : ℝ → Mat n ℝ) : Prop :=
  AEMeasurable B time ∧ ∀ᵐ t ∂time, B t ∈ convexHull ℝ (range A)

/-- A trajectory is locally absolutely continuous and solves (1.1) almost everywhere. -/
def Solves (B : ℝ → Mat n ℝ) (x : ℝ → State n) : Prop :=
  (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval x 0 T) ∧
  ∀ᵐ t ∂time, HasDerivAt x ((B t).mulVec (x t)) t

/-- The transition from zero produces a solution for every initial vector
and represents every solution. This includes existence and forward uniqueness. -/
def Transition (B Φ : ℝ → Mat n ℝ) : Prop :=
  Φ 0 = 1 ∧ (∀ v, Solves B (fun t => (Φ t).mulVec v)) ∧
  ∀ x, Solves B x → ∀ t : ℝ, 0 ≤ t → x t = (Φ t).mulVec (x 0)

/-- A bound from time zero, in the induced Euclidean norm, for this entire law. -/
def Decay (B : ℝ → Mat n ℝ) (C η : ℝ) : Prop :=
  ∃ Φ, Transition B Φ ∧ ∀ t : ℝ, 0 ≤ t → ‖Φ t‖ ≤ C * Real.exp (-η * t)

/-- One pair of positive constants must cover all measurable listed laws. -/
def UES (A : Family m n) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ B, Listed A B → Decay B C η

/-- The set in the supremum in (1.2), at one real horizon. -/
def normsAt (A : Family m n) (T : ℝ) : Set ℝ :=
  {r | ∃ B Φ, Listed A B ∧ Transition B Φ ∧ r = ‖Φ T‖}

/-- Graph of the maximal Lyapunov exponent in (1.2). Existence of transitions,
genuine positive finite suprema, and an actual limit are required. -/
def HasExponent (A : Family m n) (r : ℝ) : Prop :=
  (∀ B, Listed A B ∨ Hull A B → ∃ Φ, Transition B Φ) ∧
  (∀ T : ℝ, 0 ≤ T → (normsAt A T).Nonempty ∧ BddAbove (normsAt A T) ∧
    0 < sSup (normsAt A T)) ∧
  Tendsto (fun T : ℝ => Real.log (sSup (normsAt A T)) / T) atTop (𝓝 r)

/-- The sign test uses the same limit even at the boundary. -/
def Nonnegative (A : Family m n) : Prop := ∃ r, HasExponent A r ∧ 0 ≤ r

/-- Periodicity modulo null sets with some positive real period. -/
def Periodic (B : ℝ → Mat n ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ ∀ᵐ t ∂time, B (t + p) = B t

/-- Every bounded initial interval has a finite partition into listed holds
of positive length. No lower bound on all the lengths is imposed. -/
def LocalHolds (A : Family m n) (B : ℝ → Mat n ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ (k : ℕ) (u : ℕ → ℝ), 0 < k ∧ u 0 = 0 ∧ u k = T ∧
    ∀ j < k, u j < u (j+1) ∧ ∃ i : Fin m,
      ∀ᵐ t ∂volume.restrict (Ico (u j) (u (j+1))), B t = A i

/-- A single nonperiodic listed law and a single trajectory with a positive
Euclidean lower bound at every real time, including zero. -/
def Witness (A : Family m n) : Prop :=
  ∃ B, Listed A B ∧ LocalHolds A B ∧ ¬ Periodic B ∧ ∃ x, Solves B x ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → δ ≤ Real.sqrt (∑ i, (x t i)^2)

/-- A finite binary string. -/
abbrev Bits := List Bool

/-- A self-delimiting natural number: unary bit length, separator, then low bit first. -/
def natBits (a : ℕ) : Bits := List.replicate a.bits.length true ++ [false] ++ a.bits

/-- Sign, absolute numerator and positive denominator of a reduced rational. -/
def ratBits (q : ℚ) : Bits :=
  [decide (q.num < 0)] ++ natBits q.num.natAbs ++ natBits q.den

/-- A nonempty rational list of positive order. Both sizes may vary with the input. -/
structure Input where
  modes : ℕ
  order : ℕ
  hm : 0 < modes
  hn : 0 < order
  data : Fin modes → Mat order ℚ

/-- Interpret the rational data as real matrices. -/
def Input.real (a : Input) : Family a.modes a.order :=
  fun i => (a.data i).map (fun q => (q : ℝ))

/-- Sizes followed by the matrices in mode, row and column order. -/
def Input.bits (a : Input) : Bits :=
  natBits a.modes ++ natBits a.order ++
    (List.ofFn fun i => (List.ofFn fun j =>
      (List.ofFn fun k => ratBits (a.data i j k)).flatten).flatten).flatten

/-- A single total algorithm for all sizes and precisions. The limit and
the strict sign equivalence refer to the same list, independently of k. -/
def UniformComputation : Prop :=
  ∃ f : Bits × ℕ → Bits, Computable f ∧ ∀ a : Input, ∃ r : ℝ,
    HasExponent a.real r ∧ (UES a.real ↔ r < 0) ∧
    ∀ k : ℕ, ∃ q : ℚ, f (a.bits, k) = ratBits q ∧ |(q : ℝ) - r| ≤ (1 / 2 : ℝ)^k

/-- The language of yes instances is c.e. Every c.e. predicate reduces by
a total computable map whose outputs are legal on negative inputs too. -/
def CEComplete {X : Type} (bits : X → Bits) (P : X → Prop) : Prop :=
  REPred (fun b => ∃ x, bits x = b ∧ P x) ∧
  ∀ S : ℕ → Prop, REPred S → ∃ f : ℕ → X, Computable (bits ∘ f) ∧ ∀ i, S i ↔ P (f i)

/-- The complement of the yes language is c.e., and every co-c.e. predicate
reduces to this problem with legal outputs on both sides. -/
def CoCEComplete {X : Type} (bits : X → Bits) (P : X → Prop) : Prop :=
  REPred (fun b => ¬ ∃ x, bits x = b ∧ P x) ∧
  ∀ S : ℕ → Prop, REPred (fun i => ¬ S i) →
    ∃ f : ℕ → X, Computable (bits ∘ f) ∧ ∀ i, S i ↔ P (f i)

/-- All three problems for one and the same encoding and assignment of lists. -/
def Classification {X : Type} (bits : X → Bits) (lists : X → Input) : Prop :=
  CEComplete bits (fun x => UES (lists x).real) ∧
  CoCEComplete bits (fun x => HasExponent (lists x).real 0) ∧
  CoCEComplete bits (fun x => Nonnegative (lists x).real)

/-- Legal inputs on the line are precisely the open-unit dyadics. -/
def InteriorDyadic (q : ℚ) : Prop := 0 < q ∧ q < 1 ∧ ∃ k : ℕ, q.den = 2^k

/-- Fixed rational entries, one off-diagonal site, and the Y group of §9.2.
The entry of template at the site is overwritten. -/
structure Line where
  order : ℕ
  positive : 0 < order
  first : Mat order ℚ
  template : Mat order ℚ
  row : Fin order
  col : Fin order
  offDiag : row ≠ col
  Y : Finset (Fin order)
  rowY : row ∈ Y
  colX : col ∉ Y

/-- The rational and real specializations share this single affine formula. -/
def Line.pair (L : Line) {K : Type} [Field K] [CharZero K] (s : K) :
    Fin 2 → Mat L.order K :=
  fun i => if i = 0 then L.first.map (fun q => (q : K)) else
    Matrix.of fun j k => if j = L.row ∧ k = L.col then -(1 + s) / 2 else (L.template j k : K)

/-- The fixed pair as a finite rational-list input. -/
def Line.input (L : Line) (q : ℚ) : Input :=
  ⟨2, L.order, by decide, L.positive, L.pair q⟩

/-- The diagonal weights for ξ = 1, fixed throughout a trajectory. -/
def Line.weight (L : Line) (s : ℝ) (i : Fin L.order) : ℝ :=
  if i ∈ L.Y then (1 + s)⁻¹ else 1

/-- The common quadratic norm at s, including the square root. -/
def Line.normAt (L : Line) (s : ℝ) (x : State L.order) : ℝ :=
  Real.sqrt (∑ i, L.weight s i * (x i)^2)

/-- At each fixed real parameter the common norm is nonincreasing along all
hull trajectories. Exponential estimates may depend on the periodic law. -/
def Line.dynamics (L : Line) (s : ℝ) : Prop :=
  let A := L.pair s
  (∃ r, HasExponent A r ∧ r ≤ 0 ∧ (UES A ↔ r < 0)) ∧
  (∀ i, 0 < L.weight s i) ∧
  (∀ B, Hull A B → ∀ x, Solves B x → AntitoneOn (fun t => L.normAt s (x t)) (Ici 0)) ∧
  (∀ B, Hull A B → Periodic B → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η) ∧
  (¬ UES A → Witness A)

/-- A full-box-or-silence program for §4.1. Use all binary strings as programs:
the string of length-lex rank e (starting at zero) runs Code.ofNatCode e.
On blank input dovetail its bounded evaluations on record numbers, printing
each distinct output once. Reserve 0 for (-1,2). Here we ignore the record
number, run the given computation, then return 0 exactly if it halts. -/
def boxProgram (p : Code × ℕ) : Code := .comp .zero (.comp p.1 (.const p.2))

/-- Equation (4.2). This is (a_e + b_e)/2 for the index e of the compiled program. -/
def midpoint (p : Code × ℕ) : ℚ := 5 / 2 ^ ((boxProgram p).encodeCode + 3)

/-- A specific many-one map from universal halting to both input formats.
The same parameter tests nonhalting in both boundary questions. -/
def Line.reduction (L : Line) : Prop :=
  Computable (fun p => ratBits (midpoint p)) ∧
  Computable (fun p => (L.input (midpoint p)).bits) ∧
  ∀ p : Code × ℕ, InteriorDyadic (midpoint p) ∧
    let A := L.pair (midpoint p : ℝ)
    let H := (p.1.eval p.2).Dom
    (H ↔ UES A) ∧ (¬ H ↔ HasExponent A 0) ∧ (¬ H ↔ Nonnegative A)

/-- Theorem A, pp. 1–2. The same line realizes the reductions, all three
completeness claims and every real-parameter dynamical assertion.
Statement candidate awaiting independent semantic review. -/
theorem theoremA :
    UniformComputation ∧ Classification Input.bits id ∧
    ∃ L : Line,
      (∀ q : ℚ, (L.input q).real = L.pair (q : ℝ)) ∧
      Classification (fun q : {q : ℚ // InteriorDyadic q} => ratBits q.val)
        (fun q => L.input q.val) ∧
      L.reduction ∧ ∀ s ∈ Icc (0 : ℝ) 1, L.dynamics s := by
  sorry

end SwitchingUES
