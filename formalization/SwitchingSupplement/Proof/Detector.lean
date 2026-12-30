module

public import SwitchingSupplement.Proof.Endpoints

/-! The rational skew system and the simultaneous observation requirements used by the two couplings. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


open Pencils

def spin (l : ℚ) (x : Vec Bool) (b : Bool) := if b then (l:ℝ) * x false else -((l:ℝ) * x true)

structure Detector (p : ℕ) (I J O : Type) [Fintype I] [Fintype J] where
  U : Chain J
  freq : Fin p → ℚ
  K : FieldOp I
  pencil : Pencil K
  skew : ∀ v x, ∑ i, x i * K v x i = 0
  key : I
  constant : ∀ v x, K v x key = 0
  insensitive : ∀ (v : ℝ) (x y : Vec I), (∀ i, i ≠ key → x i = y i) → K v x = K v y
  C : O → Vec I → ℝ
  P : Vec I → Vec J
  Z : Vec I → ℝ
  E : Fin p → Vec I → Vec J
  R : Fin p → Vec I → Vec Bool
  d₀ : Vec I → ℝ
  d : Fin p → Vec I → ℝ
  ratC : ∀ i, Form (C i)
  ratP : ∀ i, Form (fun x => P x i)
  ratZ : Form Z
  ratE : ∀ i j, Form (fun x => E i x j)
  ratR : ∀ i b, Form (fun x => R i x b)
  rat₀ : Form d₀
  ratD : ∀ i, Form (d i)

namespace Detector
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J] (S : Detector p I J O)

def Quiet (v : Law) (x : ℝ → Vec I) :=
  Motion S.K v x ∧ ∀ t, 0 ≤ t → ∀ j, S.C j (x t) = 0

structure Jets (v : Law) (x : ℝ → Vec I) (t : ℝ) : Prop where
  p : DAt (S.P ∘ x) (S.U.drive (v t) (S.P (x t)) (S.Z (x t))) t
  z : HasDerivAt (S.Z ∘ x) (-(v t * S.U.obs (S.P (x t)))) t
  e : ∀ i, DAt (S.E i ∘ x) (S.U.A (S.E i (x t))) t
  r : ∀ i, DAt (S.R i ∘ x) (spin (S.freq i) (S.R i (x t))) t
  obs : ∀ i, S.U.obs (S.E i (x t)) = S.R i (x t) false

structure Track (v : Law) (x : ℝ → Vec I) (s : Point p) (T : Set ℝ) : Prop where
  motion : Motion S.K v x
  key : x 0 S.key = 1
  jets : ∀ᵐ t ∂time, S.Jets v x t
  output : ∀ t ∈ T, ∀ j, S.C j (x t) = 0
  readout : ∀ t ∈ T, ∀ i, S.d i (x t) = s i * S.d₀ (x t)

structure Rigid (v : Law) (x : ℝ → Vec I) (s : Point p) : Prop
    extends S.Track v x s (Ici 0) where
  spans : ∀ y, S.Quiet v y → ∃ c : ℝ, ∀ t, 0 ≤ t → y t = c • x t
  movingZ : ¬ ∀ᵐ t ∂time, v t * S.Z (x t) = 0
  movingD : ¬ ∀ᵐ t ∂time, v t * S.d₀ (x t) = 0
  distinct : ∀ c : Fin p → ℝ, (∀ᵐ t ∂time, v t * ∑ i, c i * S.R i (x t) false = 0) →
    ∀ i, c i = 0

structure Exact (K : Set (Point p)) : Prop where
  recover : ∀ v, Control v → ∀ y, S.Quiet v y → y 0 ≠ 0 →
    ¬ Repeats v ∧ ∃ s ∈ K, ∃ x, S.Rigid v x s
  realize : ∀ s ∈ K, ∃ v, Control v ∧ ∃ x, S.Track v x s (Ici 0)

variable {S} {v : Law} {x : ℝ → Vec I} {s : Point p} {T : Set ℝ}

theorem Track.ne (h : S.Track v x s T) : x 0 ≠ 0 :=
  fun e => zero_ne_one ((congrFun e S.key).symm.trans h.key)

theorem Track.quiet (h : S.Track v x s (Ici 0)) : S.Quiet v x := ⟨h.motion,h.output⟩

theorem Rigid.detect (h : S.Rigid v x s) : ∃ t, 0 ≤ t ∧ S.d₀ (x t) ≠ 0 := by
  by_contra! e
  apply h.movingD
  filter_upwards [ae_time_ge] with t ht
  rw [e _ ht,mul_zero]

end Detector

end SwitchingUES.Supplement
