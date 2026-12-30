module

public import SwitchingUES.Proof.Dynamics

/-! The scalar pencil data used in §9.2, with the one parameter and ξ = 1. All readouts are rational linear forms. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

/-- The controllable skew block of the scalar construction. -/
structure Chain (J : Type) [Fintype J] where
  A : Vec J → Vec J
  ratA : ∀ j, Form (fun x => A x j)
  b : J → ℚ
  L : ℚ
  skew : ∀ x, ∑ j, x j * A x j = 0

namespace Chain
variable (U : Chain J)

def obs (p : Vec J) : ℝ := ∑ j, (U.b j : ℝ) * p j

theorem ratObs : Form U.obs := ⟨U.b,fun _ => rfl⟩

def drive (v : ℝ) (p : Vec J) (z : ℝ) : Vec J :=
  fun j => U.A p j + v * ((U.b j : ℝ) * z)

def rot (r : Vec Bool) (i : Bool) := if i then (U.L:ℝ) * r false else -(U.L * r true)

theorem balance (p : Vec J) (z v : ℝ) :
    ∑ j, p j * U.drive v p z j = v * z * U.obs p := by
  simp only [drive, mul_add,Finset.sum_add_distrib,U.skew,zero_add,obs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem aff_drive (e : J → I) (c : I) (j : J) :
    Aff (fun v (x : Vec I) => U.drive v (x ∘ e) (x c) j) :=
  (.const ((U.ratA j).restrict e) : Aff _).add (.slope (.mul _ (.get c)))

theorem aff_obs (e : J → I) : Aff (fun v (x : Vec I) => v * U.obs (x ∘ e)) :=
  .slope (U.ratObs.restrict e)

theorem ratRot (i : Bool) : Form (fun r => U.rot r i) := by
  cases i
  · exact (.mul U.L (.get true) : Form _).neg
  · exact .mul U.L (.get false)

end Chain

/-- All finite arrays chosen before the varying real parameter. -/
structure Scalar (I J D : Type) [Fintype I] [Fintype J] [Fintype D] where
  U : Chain J
  K : FieldOp I
  aff : Pencil K
  skew : ∀ v x, ∑ i, x i * K v x i = 0
  C : D → Vec I → ℝ
  ratC : ∀ d, Form (C d)
  P : Vec I → Vec J
  Z : Vec I → ℝ
  E : Vec I → Vec J
  R : Vec I → Vec Bool
  d₀ : Vec I → ℝ
  d₁ : Vec I → ℝ
  ratP : ∀ j, Form (fun x => P x j)
  ratZ : Form Z
  ratE : ∀ j, Form (fun x => E x j)
  ratR : ∀ j, Form (fun x => R x j)
  rat₀ : Form d₀
  rat₁ : Form d₁

namespace Scalar
variable (S : Scalar I J D)

structure Quiet (v : Law) (x : ℝ → Vec I) : Prop where
  motion : Motion S.K v x
  output : ∀ t, 0 ≤ t → ∀ d, S.C d (x t) = 0

theorem Quiet.scale {S : Scalar I J D} {v : Law} {x : ℝ → Vec I}
    (h : S.Quiet v x) (c : ℝ) : S.Quiet v (fun t => c • x t) := by
  refine ⟨h.motion.scale S.aff c,fun t ht d => ?_⟩
  rw [(S.ratC d).scale,h.output t ht,mul_zero]

/-- Differential facts about a normalized scalar motion. -/
structure Jets (v : Law) (x : ℝ → Vec I) (t : ℝ) : Prop where
  p : DAt (S.P ∘ x) (S.U.drive (v t) (S.P (x t)) (S.Z (x t))) t
  z : HasDerivAt (S.Z ∘ x) (-(v t * S.U.obs (S.P (x t)))) t
  e : DAt (S.E ∘ x) (S.U.A (S.E (x t))) t
  r : DAt (S.R ∘ x) (S.U.rot (S.R (x t))) t
  obs : S.U.obs (S.E (x t)) = S.R (x t) false

structure Normal (v : Law) (x : ℝ → Vec I) (ρ : ℝ) : Prop where
  quiet : S.Quiet v x
  ne : x 0 ≠ 0
  jets : ∀ᵐ t ∂time, S.Jets v x t
  readout : ∀ t, 0 ≤ t → S.d₁ (x t) = ρ * S.d₀ (x t)

structure Rigid (v : Law) (x : ℝ → Vec I) (ρ : ℝ) : Prop extends S.Normal v x ρ where
  spans : ∀ y, S.Quiet v y → ∃ c : ℝ, ∀ t, 0 ≤ t → y t = c • x t
  detect : ∃ t, 0 ≤ t ∧ S.d₀ (x t) ≠ 0
  movingZ : ¬ ∀ᵐ t ∂time, v t * S.Z (x t) = 0
  movingR : ¬ ∀ᵐ t ∂time, v t * S.R (x t) false = 0

end Scalar
end SwitchingUES.Pencils
