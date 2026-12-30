module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Computability.Halting
public import Mathlib.Data.Nat.Bits
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Regions, rank and limits of effective stability tests

Statement candidates for Haibo Lu, *Undecidability of uniform exponential stability
under continuous-time switching between two matrices*, commit
32088ce78428dc921691752a2d46c6ec5e37657c. Only the three final declarations
have holes. Theorem B and Corollary 12.1 share a single line witness.

The common ODE and line definitions below reproduce the reviewed SwitchingUES
model. The supplementary definitions begin at namespace Supplement.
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

section
theorem UniformComputation._proof_1 : (1+1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
attribute [local instance] UniformComputation._proof_1
/-- The rational and real specializations share this single affine formula. -/
def Line.pair (L : Line) {K : Type} [Field K] [CharZero K] (s : K) :
    Fin 2 → Mat L.order K :=
  fun i => if i = 0 then L.first.map (fun q => (q : K)) else
    Matrix.of fun j k => if j = L.row ∧ k = L.col then -(1 + s) / 2 else (L.template j k : K)

end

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


namespace Supplement

theorem Pair.eval._proof_1 :
  @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (1+1) := Nat.instNeZeroSucc
theorem InRecord._proof_1 : (1+1).AtLeastTwo := Nat.instAtLeastTwoHAddOfNat 1
theorem LineOfA._proof_1 :
  @CharZero ℝ (@AddCommMonoidWithOne.toAddMonoidWithOne ℝ
    (@NonAssocSemiring.toAddCommMonoidWithOne ℝ
      (@Semiring.toNonAssocSemiring ℝ
        (@Ring.toSemiring ℝ
          (@DivisionRing.toRing ℝ (@Field.toDivisionRing ℝ Real.instField)))))) :=
  @FloorSemiring.instCharZero ℝ
    (@Ring.toSemiring ℝ (@DivisionRing.toRing ℝ (@Field.toDivisionRing ℝ Real.instField)))
    Real.partialOrder
    (@FloorRing.toFloorSemiring ℝ Real.instRing Real.linearOrder Real.instFloorRing)


variable {p : ℕ}

/-- Coordinates in the ambient parameter space. Theorem C also allows p = 0. -/
abbrev Point (p : ℕ) := Fin p → ℝ

/-- The full closed unit cube. -/
def cube (p : ℕ) : Set (Point p) := Icc 0 1

/-- An affine scalar function, specified by its constant coefficient and all slopes. -/
structure Aff (p : ℕ) (R : Type) where
  bias : R
  slope : Fin p → R

/-- Evaluation of a real or rational affine entry at a real parameter. -/
def Aff.eval {R : Type} [Field R] [Algebra R ℝ] (f : Aff p R) (s : Point p) : ℝ :=
  algebraMap R ℝ f.bias + ∑ i, algebraMap R ℝ (f.slope i) * s i

/-- A list of m affine matrices of order n. Both sizes are positive in the results. -/
abbrev Table (p m n : ℕ) (R : Type) := Fin m → Mat n (Aff p R)

/-- Real list obtained by specializing every entry at the same point. -/
def atPoint {R : Type} [Field R] [Algebra R ℝ] (A : Table p m n R) (s : Point p) :
    Family m n := fun j => (A j).map (fun f => f.eval s)

/-! ## Theorem B. Programs and rational affine families -/

/-- Dovetail all record numbers and time budgets on blank input. Program e
has the binary word of length-lexicographic rank e, beginning with rank zero.
This is the same numbering used for the line of Theorem A. -/
def Prints (e r : ℕ) : Prop :=
  ∃ j k : ℕ, r ∈ Code.evaln k (Code.ofNatCode e) j

/-- A positive record encodes the p ordered pairs of rational endpoint words. -/
def boxCode (l u : Fin p → ℚ) : ℕ :=
  Encodable.encode (List.ofFn fun i => (ratBits (l i), ratBits (u i))) + 1

section
attribute [local instance] InRecord._proof_1
/-- Record zero denotes (-1,2)^p. All other valid records are open rational
boxes. Malformed records contribute no points. Boxes may extend past the cube. -/
def InRecord (r : ℕ) (s : Point p) : Prop :=
  (r = 0 ∧ ∀ i, s i ∈ Ioo (-1 : ℝ) 2) ∨
  ∃ l u : Fin p → ℚ, r = boxCode l u ∧ ∀ i, s i ∈ Ioo (l i : ℝ) (u i : ℝ)

end

/-- The relatively open set printed by program e. Repetitions and silence are allowed. -/
def printedOpen (p e : ℕ) : Set (Point p) :=
  {s ∈ cube p | ∃ r, Prints e r ∧ InRecord r s}

/-- K_e is the relative complement in the closed cube, including its boundary. -/
def closedAt (p e : ℕ) : Set (Point p) := cube p \ printedOpen p e

/-- All zero loci on the cube, with no sign restriction on the original family. -/
def ZeroRegion (K : Set (Point p)) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ A : Table p m n ℚ,
    K = {s ∈ cube p | HasExponent (atPoint A s) 0}

/-- All UES loci on the cube. Positive exponents are possible outside such a locus. -/
def StableRegion (U : Set (Point p)) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ A : Table p m n ℚ,
    U = {s ∈ cube p | UES (atPoint A s)}

/-- An ordered rational affine pair. The first mode has no parameter inputs. -/
structure Pair (p : ℕ) where
  order : ℕ
  positive : 0 < order
  first : Mat order ℚ
  second : Mat order (Aff p ℚ)

section
attribute [local instance] Pair.eval._proof_1
/-- The two generators at a fixed parameter, in list order. -/
def Pair.eval (P : Pair p) (s : Point p) : Family 2 P.order :=
  fun i => if i = 0 then P.first.map (fun q => (q : ℝ))
    else P.second.map (fun f => f.eval s)

end

/-- A self-delimiting binary table of p+2 rational matrices. The encoded
order is followed by G₀, the intercept of G₁, and its p coefficient matrices.
The mode count field of Input records the number of coefficient matrices. -/
def Pair.bits (P : Pair p) : Bits :=
  Input.bits ⟨p + 2, P.order, Nat.zero_lt_succ _, P.positive,
    Fin.cons P.first (Fin.cons (P.second.map Aff.bias)
      (fun i => P.second.map (fun f => f.slope i)))⟩

/-- Left endpoint of the e-th slab in (4.1). -/
def left (e : ℕ) : ℚ := 1 / 2^(e+1)

/-- Right endpoint of the e-th slab in (4.1). -/
def right (e : ℕ) : ℚ := 3 / 2^(e+2)

/-- F_e changes only the first coordinate. Write p = d+1 to name that coordinate. -/
def slab {d : ℕ} (e : ℕ) (s : Point (d+1)) : Point (d+1) :=
  fun i => if i = 0 then (left e : ℝ) + ((right e - left e : ℚ) : ℝ) * s 0 else s i

/-- K_* in (4.1), with the accumulation face and the exact images of K_e in closed slabs. -/
def universalClosed (d : ℕ) : Set (Point (d+1)) :=
  {s ∈ cube (d+1) | s 0 = 0} ∪ ⋃ e : ℕ, slab e '' closedAt (d+1) e

/-- Precompose an affine entry with F_e by rational coefficient arithmetic. -/
def Aff.rescale {d : ℕ} (f : Aff (d+1) ℚ) (e : ℕ) : Aff (d+1) ℚ :=
  ⟨f.bias + f.slope 0 * left e,
    fun i => if i = 0 then f.slope 0 * (right e - left e) else f.slope i⟩

/-- Restrict this very pair to a slab. Its dimension and first matrix stay fixed. -/
def Pair.rescale {d : ℕ} (P : Pair (d+1)) (e : ℕ) : Pair (d+1) :=
  { P with second := P.second.map (fun f => f.rescale e) }

/-! ## Fixed-parameter dynamics and the three realizations -/

/-- The complex roots of the characteristic polynomial after scalar extension. -/
def Root (M : Mat n ℝ) (z : ℂ) : Prop := (M.map Complex.ofReal).charpoly.IsRoot z

/-- A common bound over the entire cube and all intervals. For each transition
the parameter is fixed. The shifted transition starts afresh at time a. -/
def BoundedOnCube (P : Pair p) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s ∈ cube p, ∀ B, Hull (P.eval s) B →
    ∀ a : ℝ, 0 ≤ a → ∃ Φ, Transition (fun t => B (t+a)) Φ ∧
      ∀ h : ℝ, 0 ≤ h → ‖Φ h‖ ≤ C

/-- A single strictly positive spectral margin for every point of every
fixed-parameter hull, including both endpoints of each hull. -/
def UniformHurwitz (P : Pair p) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ cube p, ∀ M ∈ convexHull ℝ (range (P.eval s)),
    ∀ z : ℂ, Root M z → z.re ≤ -δ

/-- Equation (1.3), its strict sign test, and the common dynamical assertions.
The periodic decay constants may depend on the parameter and the law. -/
def Realizes (P : Pair p) (K : Set (Point p)) : Prop :=
  (∀ s ∈ cube p, ∃ r : ℝ, HasExponent (P.eval s) r ∧ r ≤ 0 ∧
    (r = 0 ↔ s ∈ K) ∧ (UES (P.eval s) ↔ r < 0)) ∧
  BoundedOnCube P ∧ UniformHurwitz P ∧
  ∀ s ∈ cube p, ∀ B, Hull (P.eval s) B → Periodic B →
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η

/-- A single norm is nonincreasing at every pair of nonnegative times
along all hull solutions. -/
def Nonincreasing (A : Family m n) (N : State n → ℝ) : Prop :=
  ∀ B, Hull A B → ∀ x, Solves B x → AntitoneOn (fun t => N (x t)) (Ici 0)

/-- Countable range up to the null sets of the switching model. -/
def CountablyValued (B : ℝ → Mat n ℝ) : Prop :=
  ∃ S : Set (Mat n ℝ), S.Countable ∧ ∀ᵐ t ∂time, B t ∈ S

/-- On each positive-length interval of each such law the induced operator
norm is strictly less than one. The factor is common to all initial vectors. -/
def StrictOnIntervals (A : Family m n) (N : State n → ℝ) : Prop :=
  ∀ B, Hull A B → CountablyValued B → ∀ a b : ℝ, 0 ≤ a → a < b →
    ∃ Φ, Transition (fun t => B (t+a)) Φ ∧
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x, N ((Φ (b-a)).mulVec x) ≤ c * N x

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Real Lie generation under the matrix commutator, in the full matrix space. -/
def Generates (A : Family 2 n) : Prop :=
  LieSubalgebra.lieSpan ℝ (Mat n ℝ) (range A) = ⊤

/-- The norm for Q = diag(w), Euclidean when all weights are one. -/
def diagonalNorm (w x : State n) : ℝ := Real.sqrt (∑ i, w i * (x i)^2)

section
attribute [local instance] Pair.eval._proof_1
/-- A varying site is detected by unequal actual values on the cube. -/
def Varies (P : Pair p) (i j : Fin P.order) : Prop :=
  ∃ s ∈ cube p, ∃ t ∈ cube p, P.eval s 1 i j ≠ P.eval t 1 i j

end

/-- B(1). Exactly p distinct sites vary in one column. At each fixed s
the same positive diagonal form gives both norm conclusions. -/
def OneColumn (P : Pair p) : Prop :=
  (∃ j : Fin P.order, ∃ rows : Fin p ↪ Fin P.order,
    ∀ i k, Varies P i k ↔ k = j ∧ i ∈ range rows) ∧
  ∀ s ∈ cube p, Generates (P.eval s) ∧ ∃ w : State P.order, (∀ i, 0 < w i) ∧
    Nonincreasing (P.eval s) (diagonalNorm w) ∧ StrictOnIntervals (P.eval s) (diagonalNorm w)

section
attribute [local instance] InRecord._proof_1 Pair.eval._proof_1
/-- B(2). One orthogonal projection works for all parameters and both modes.
Only the change of the second mode with the parameter has the rank bound. -/
def FixedProjection (P : Pair p) : Prop :=
  (∃ D : Mat P.order ℝ, D.transpose = D ∧ D * D = D ∧
    ∀ s ∈ cube p, ∀ j, (2⁻¹ : ℝ) • (P.eval s j + (P.eval s j).transpose) = -D) ∧
  (∀ s ∈ cube p, ∀ t ∈ cube p,
    let Δ := P.eval s 1 - P.eval t 1
    Δ.transpose = -Δ ∧ Δ.rank ≤ 2) ∧
  ∀ s ∈ cube p, Generates (P.eval s) ∧ Nonincreasing (P.eval s) (diagonalNorm 1) ∧
    StrictOnIntervals (P.eval s) (diagonalNorm 1)

/-- B(3). Both generators are strictly positive off the diagonal.
A parameter change has rank at most one and can affect many entries. -/
def PositivePair (P : Pair p) : Prop :=
  (∀ s ∈ cube p, ∀ j i k, i ≠ k → 0 < P.eval s j i k) ∧
  ∀ s ∈ cube p, ∀ t ∈ cube p, (P.eval s 1 - P.eval t 1).rank ≤ 1

end

/-- One pair for each positive parameter dimension p = d+1. -/
abbrev Masters := (d : ℕ) → Pair (d+1)

/-- A single total algorithm outputs all master coefficients. Another, on
(d,e), outputs all coefficients after the prescribed rational substitution.
The order and G₀ depend only on d in each version. -/
def Effective (U : Masters) (version : ∀ {p : ℕ}, Pair p → Prop) : Prop :=
  Computable (fun d => (U d).bits) ∧
  Computable (fun z : ℕ × ℕ => ((U z.1).rescale z.2).bits) ∧
  ∀ d, Realizes (U d) (universalClosed d) ∧ version (U d) ∧
    ∀ e, (∀ s : Point (d+1), ((U d).rescale e).eval s = (U d).eval (slab e s)) ∧
      Realizes ((U d).rescale e) (closedAt (d+1) e) ∧ version ((U d).rescale e)

/-! ## Theorem C. Vertex switching and closed faces -/

/-- A nonempty compact polytope, possibly in a proper affine subspace. -/
def Polytope (P : Set (Point p)) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ ∃ V : Finset (Point p), P = convexHull ℝ (V : Set (Point p))

/-- Rationality means that every vertex has rational coordinates. -/
def RationalPolytope (P : Set (Point p)) : Prop :=
  ∀ s ∈ P.extremePoints ℝ, ∀ i, ∃ q : ℚ, s i = (q : ℝ)

/-- The family is given by rational affine coefficients, including its intercepts. -/
def RationalTable (A : Table p m n ℝ) : Prop :=
  ∃ B : Table p m n ℚ, ∀ s, atPoint A s = atPoint B s

/-- An arbitrary union of closed convex faces, allowing the empty union and P.
Extremality requires both endpoints of any segment meeting a face internally. -/
def FaceUnion (P Z : Set (Point p)) : Prop :=
  ∃ 𝓕 : Set (Set (Point p)), (∀ F ∈ 𝓕, IsClosed F ∧ Convex ℝ F ∧ IsExtreme ℝ P F) ∧
    Z = ⋃₀ 𝓕

/-- Rank is tested within mode j for every pair of parameters of P. -/
def RankOneOn (P : Set (Point p)) (A : Table p m n ℝ) : Prop :=
  ∀ j, ∀ s ∈ P, ∀ t ∈ P, (atPoint A s j - atPoint A t j).rank ≤ 1

/-- Index every pair consisting of a vertex and a mode exactly once. -/
abbrev VertexIndex (P : Set (Point p)) (m k : ℕ) :=
  Fin k ≃ (↥(P.extremePoints ℝ) × Fin m)

/-- One list allowing arbitrary switching between different vertices as well as modes. -/
def vertexList {P : Set (Point p)} {k : ℕ}
    (A : Table p m n ℝ) (e : VertexIndex P m k) : Family k n :=
  fun i => atPoint A (e i).1.val (e i).2

/-- The fixed-parameter exponents are genuine limits, point by point on P. -/
def Exponents (P : Set (Point p)) (A : Table p m n ℝ) (r : Point p → ℝ) : Prop :=
  ∀ s ∈ P, HasExponent (atPoint A s) (r s)

/-- A norm on the real state space with no prescribed shape. -/
def IsStateNorm (N : State n → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ c : ℝ, ∀ x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x+y) ≤ N x + N y)

/-- Forward assertion, with the vertex enumeration, Λ and all λ(s) supplied
as conclusions. No common norm or joint sign is assumed for propagation. -/
def Propagation (P : Set (Point p)) (A : Table p m n ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ e : VertexIndex P m k, ∃ Λ : ℝ, ∃ r : Point p → ℝ,
    HasExponent (vertexList A e) Λ ∧ Exponents P A r ∧
    ((∃ s ∈ intrinsicInterior ℝ P, r s = Λ) → ∀ t ∈ P, r t = Λ) ∧
    (Λ ≤ 0 → FaceUnion P {s ∈ P | r s = 0})

/-- Converse with the same rank bound. One norm controls the entire vertex
hull, hence also every fixed-parameter hull. Its choice precedes the laws. -/
def FaceRealization (P Z : Set (Point p)) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ∃ A : Table p m n ℝ,
    RankOneOn P A ∧ (RationalPolytope P → RationalTable A) ∧
    (∃ r : Point p → ℝ, Exponents P A r ∧ Z = {s ∈ P | r s = 0}) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ e : VertexIndex P m k,
      (∃ Λ : ℝ, HasExponent (vertexList A e) Λ ∧ Λ ≤ 0) ∧
      ∃ N : State n → ℝ, IsStateNorm N ∧ Nonincreasing (vertexList A e) N ∧
        ∀ s ∈ P, Nonincreasing (atPoint A s) N

/-! ## Corollary 12.1. The original dyadic input and its metric -/

section
attribute [local instance] LineOfA._proof_1
/-- The exact line clause of Theorem A, including the common reduction.
Only q is supplied as input. Every real parameter in [0,1] has the stated dynamics. -/
def LineOfA (L : Line) : Prop :=
  (∀ q : ℚ, (L.input q).real = L.pair (q : ℝ)) ∧
  Classification (fun q : {q : ℚ // InteriorDyadic q} => ratBits q.val)
    (fun q => L.input q.val) ∧
  L.reduction ∧ ∀ s ∈ Icc (0 : ℝ) 1, L.dynamics s

end

/-- Write L as a one-parameter table, with the designated off-diagonal entry
equal to -(1+s)/2 and every other coefficient unchanged. -/
def lineTable (L : Line) : Pair 1 where
  order := L.order
  positive := L.positive
  first := L.first
  second := Matrix.of fun i j => if i = L.row ∧ j = L.col then
    ⟨-1/2, fun _ => -1/2⟩ else ⟨L.template i j, fun _ => 0⟩

section
attribute [local instance] LineOfA._proof_1
/-- The stable instances on which bounds must hold. Bound functions themselves are total. -/
def StableInput (L : Line) (q : ℚ) : Prop :=
  InteriorDyadic q ∧ UES (L.pair (q : ℝ))

end

section
attribute [local instance] LineOfA._proof_1
/-- Images of all unit vectors under all listed transitions at integer time N.
Both unit and output norms are the exact quadratic norm of this line at q. -/
def unitImages (L : Line) (q : ℚ) (N : ℕ) : Set ℝ :=
  {y | ∃ B Φ x, Listed (L.pair (q : ℝ)) B ∧ Transition B Φ ∧
    L.normAt q x = 1 ∧ y = L.normAt q ((Φ (N : ℝ)).mulVec x)}

end

/-- Positive integer horizons with a genuine uniform supremum M(N) below one. -/
def horizons (L : Line) (q : ℚ) : Set ℕ :=
  {N | 0 < N ∧ (unitImages L q N).Nonempty ∧ BddAbove (unitImages L q N) ∧
    sSup (unitImages L q N) < 1}

/-- Equation (12.1). A single real homogeneous polynomial of positive degree
has strictly negative directional derivative for every mode at every x ≠ 0. -/
def Certificate (A : Family m n) (d : ℕ) : Prop :=
  0 < d ∧ ∃ V : MvPolynomial (Fin n) ℝ, V.IsHomogeneous d ∧ V.totalDegree = d ∧
    ∀ x : State n, x ≠ 0 → 0 < MvPolynomial.eval x V ∧ ∀ i,
      (∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j V) * (A i).mulVec x j) < 0

section
attribute [local instance] LineOfA._proof_1
/-- All strict certificate degrees for this pair. -/
def degrees (L : Line) (q : ℚ) : Set ℕ :=
  {d | Certificate (L.pair (q : ℝ)) d}

end

/-- Every stable input has a least value. Every total computable candidate
upper bound is exceeded by a least value at the actual binary length. -/
def NoUpperBound (L : Line) (values : ℚ → Set ℕ) : Prop :=
  (∀ q, StableInput L q → ∃ k, IsLeast (values q) k) ∧
  ∀ f : ℕ → ℕ, Computable f → ∃ q, StableInput L q ∧
    ∃ k, IsLeast (values q) k ∧ f (ratBits q).length < k

section
attribute [local instance] InRecord._proof_1
/-- Uniform computability of a sequence of real numbers in the paper's
binary rational approximation model, with precision k an input. -/
def ComputableSequence (g : ℕ → ℝ) : Prop :=
  ∃ f : ℕ × ℕ → Bits, Computable f ∧ ∀ l k : ℕ,
    ∃ a : ℚ, f (l,k) = ratBits a ∧ |(a : ℝ) - g l| ≤ (1 / 2 : ℝ)^k

end

section
attribute [local instance] LineOfA._proof_1
/-- No everywhere positive computable real function of length lower-bounds
the stability gap on the stable dyadic inputs. -/
def NoGapBound (L : Line) : Prop :=
  ¬ ∃ g : ℕ → ℝ, ComputableSequence g ∧ (∀ l, 0 < g l) ∧
    ∀ q, StableInput L q → ∃ r, HasExponent (L.pair (q : ℝ)) r ∧
      g (ratBits q).length ≤ -r

end

/-! ## Number of modes -/

/-- A total algorithm on binary words, required to be correct on every
legal input of the given mode count, with no restriction on matrix order. -/
def DecidesUES (m : ℕ) : Prop :=
  ∃ f : Bits → Bool, Computable f ∧ ∀ a : Input, a.modes = m →
    (f a.bits = true ↔ UES a.real)

/-- The characteristic polynomial test for a closed right half-plane root. -/
def BadRoot (M : Mat n ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ Root M ((u : ℂ) + (v : ℂ) * Complex.I)

/-! ## Principal statement candidates. All three proofs are pending review. -/

/-- Theorem B, p. 2, and Corollary 12.1, pp. 32–33. The one-column
master at p = 1 is the line of Theorem A, before any slab substitution.
The same line and norm occur in all three obstructions. -/
theorem theoremB_and_cutoff :
    (∀ p : ℕ, 1 ≤ p →
      (∀ K : Set (Point p), ZeroRegion K ↔ ∃ e, K = closedAt p e) ∧
      (∀ U : Set (Point p), StableRegion U ↔ ∃ e, U = printedOpen p e)) ∧
    (∃ F : Masters, Effective F OneColumn ∧
      ∃ L : Line, F 0 = lineTable L ∧ LineOfA L ∧
        (∀ s ∈ Icc (0 : ℝ) 1, StrictOnIntervals (L.pair s) (L.normAt s)) ∧
        NoUpperBound L (horizons L) ∧ NoUpperBound L (degrees L) ∧ NoGapBound L) ∧
    (∃ G : Masters, Effective G FixedProjection) ∧
    (∃ H : Masters, Effective H PositivePair) := by
  sorry

end Supplement
end SwitchingUES
