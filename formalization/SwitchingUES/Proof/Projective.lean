module

public import SwitchingUES.Proof.Rays
public import SwitchingUES.Proof.Extraction

/-! Projective input data for the finite tensor construction. All scalar observations are polynomials over the rationals. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils MeasureTheory

abbrev Port (J : Type) := J ⊕ Unit ⊕ J ⊕ Bool ⊕ Bool

namespace Port

def P (j : J) : Port J := .inl j
def Z : Port J := .inr (.inl ())
def E (j : J) : Port J := .inr (.inr (.inl j))
def R (i : Bool) : Port J := .inr (.inr (.inr (.inl i)))
def d (i : Bool) : Port J := .inr (.inr (.inr (.inr i)))

def make {B : Type} (p : J → B) (z : B) (e : J → B) (r : Bool → B)
    (a b : B) : Port J → B :=
  Sum.elim p (Sum.elim (fun _ => z) (Sum.elim e (Sum.elim r (fun i => if i then b else a))))

end Port

variable [Fintype I] [Fintype J]

/-- Values of the observations at the two points, with their ordinary differential equations. -/
structure Shows (U : Chain J) (v : Law) (ρ : ℝ) (g : ℝ → Vec (Port J)) : Prop where
  p : ∀ᵐ t ∂time, DAt (fun r => g r ∘ Port.P)
    (U.drive (v t) (g t ∘ Port.P) (g t Port.Z)) t
  z : ∀ᵐ t ∂time, HasDerivAt (fun r => g r Port.Z) (-(v t * U.obs (g t ∘ Port.P))) t
  e : ∀ᵐ t ∂time, DAt (fun r => g r ∘ Port.E) (U.A (g t ∘ Port.E)) t
  r : ∀ᵐ t ∂time, DAt (fun r => g r ∘ Port.R) (U.rot (g t ∘ Port.R)) t
  obs : ∀ᵐ t ∂time, U.obs (g t ∘ Port.E) = g t (Port.R false)
  readout : ∀ t, 0 ≤ t → g t (Port.d true) = ρ * g t (Port.d false)
  detect : ∃ t, 0 ≤ t ∧ g t (Port.d false) ≠ 0
  movingZ : ¬ ∀ᵐ t ∂time, v t * g t Port.Z = 0
  movingR : ¬ ∀ᵐ t ∂time, v t * g t (Port.R false) = 0

structure Script (I J : Type) [Fintype I] [Fintype J] where
  U : Chain J
  A : FieldOp I
  h : I
  σ : I → ℚ
  G : Set (QPoly I)
  p : Port J → QPoly I
  aff : Pencil A
  skew : ∀ r x, ∑ i, x i * A r x i = 0

namespace Script
variable (B : Script I J)

def ideal (v : Law) := pulled (complexRows B.G) (Pencil.evolve B.A v)
def point (v : Law) := ∃ x, Root (affine (B.ideal v) B.h) x
def regular := ∀ v, Control v → SimpleOrbit (B.ideal v) B.h (complexSigns B.σ)

def mean (x y : Vec I) (i : Port J) :=
  (2 : ℝ)⁻¹ * (aeval x (B.p i) + aeval y (B.p i))

structure Track (v : Law) (s : ℝ) (x y : ℝ → Vec I) : Prop where
  left : Motion B.A v x
  right : Motion B.A v y
  hx : ∀ t, x t B.h = 1
  hy : ∀ t, y t B.h = 1
  flip : ∀ t, 0 ≤ t → Flip B.σ (x t) (y t)
  rayX : ∀ t, 0 ≤ t → Ray B.G (x t)
  rayY : ∀ t, 0 ≤ t → Ray B.G (y t)
  shows : Shows B.U v s (fun t => B.mean (x t) (y t))

def plays (v : Law) (s : ℝ) := ∃ x y, B.Track v s x y

structure Lift (n : ℕ) where
  tests : Tests (Tuple n I)
  eq : ∀ x, (∀ d, tests.C d x = 0) ↔ Constraints B.G B.σ x
  read : Port J → Tensor n I → ℝ
  row : ∀ i, Form (read i)
  pure : ∀ i (x : Vec I), x B.h = 1 → read i (power n x) = aeval x (B.p i)
  grade : ∀ v, Control v → Good (B.ideal v) B.h (complexSigns B.σ) n
  recover : ∀ v, Control v → ∀ L, Grade n L → Kills (B.ideal v) L →
    Even (complexSigns B.σ) L → L ≠ 0 → B.point v
  signs : ∀ v, Control v → ∀ i, complexSigns B.σ i * complexSigns B.σ i = 1

theorem lift (hs : B.regular) : ∃ n, Nonempty (B.Lift n) := by
  classical
  let : Nonempty I := ⟨B.h⟩
  choose b hb using fun i => Tensors.read (B.p i) B.h
  obtain ⟨r,hr⟩ := Tensors.recover (complexRows B.G) B.h
  obtain ⟨n,hn,g⟩ := B.aff.degree (complexRows B.G) hs (max r (Finset.univ.sup b))
  obtain ⟨C,hc⟩ := Tensors.tests B.G B.σ (n+2)
  have h (i) : b i ≤ n+2 :=
    le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_right r (Finset.univ.sup b)) (by omega))
  choose f hf he using fun i => hb i _ (h i)
  refine ⟨n+2,⟨C,hc,f,hf,he,fun v hv => ?_,fun v hv => ?_,fun v hv => (hs v hv).signs⟩⟩
  · exact (g v hv).higher (hs v hv).fixed (by omega)
  · exact hr n (by omega) _ _ (hs v hv).fixed (hs v hv).signs (g v hv)

end Script
end SwitchingUES.Tensors
