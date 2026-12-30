module

public import SwitchingSupplement.Proof.Detector

/-! The undamped equations and their output rows at one fixed parameter. Zero output is imposed almost everywhere, including for rows that depend on the measurable control. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


open Pencils

structure Body (I O : Type) where
  K : FieldOp I
  C : ℝ → O → Vec I → ℝ

namespace Body
variable {I O : Type} (G : Body I O)

def silent (v : Law) (x : ℝ → Vec I) :=
  Motion G.K v x ∧ ∀ᵐ t ∂time, ∀ o, G.C (v t) o (x t) = 0

def works (v : Law) := ∃ x, G.silent v x ∧ x 0 ≠ 0

structure Circuit (P : Prop) : Prop where
  decode : ∀ v, Control v → G.works v → ¬ Repeats v ∧ P
  encode : P → ∃ v, Control v ∧ G.works v

structure Partial (v : Law) (x : ℝ → Vec I) (T : Set ℝ) : Prop where
  motion : Motion G.K v x
  ne : x 0 ≠ 0
  shows : ∀ t ∈ T, ∀ o, G.C (v t) o (x t) = 0

theorem Partial.works {G : Body I O} {v : Law} {x : ℝ → Vec I}
    (h : G.Partial v x (Ici 0)) : G.works v :=
  ⟨x,⟨h.motion,ae_time_ge.mono fun _ ht => h.shows _ ht⟩,h.ne⟩

/-- In the weighted identity the row and column weights of each nonzero coupling coincide. -/
structure Balanced [Fintype I] (w : Vec I) (u : Vec O) : Prop where
  weight : ∀ i, w i ∈ Icc (1/2:ℝ) 1
  row : ∀ j, u j ∈ Icc (1/2:ℝ) 1
  skew : ∀ r x, ∑ i, w i * x i * G.K r x i = 0
  support : ∀ r j i, w i ≠ u j → G.C r j (pin i) = 0
  basis : ∀ r j x, G.C r j x = ∑ i, G.C r j (pin i) * x i
  plain : ∀ x, ∑ i, x i * G.K 0 x i = 0

theorem vanish {x : ℝ → Vec I} [Fintype I] (h : Regular x)
    {f : Vec I → ℝ} (hf : Form f) (e : ∀ᵐ t ∂time, f (x t) = 0) (t : ℝ) (ht : 0 ≤ t) :
    f (x t) = 0 := by
  apply everywhere (f := fun r => f (x r)) (g := fun _ => 0)
    _ (fun _ _ => continuousOn_const) e ht
  intro T hT
  simpa only [uIcc_of_le hT.le] using (hf.ac h T hT.le).continuousOn

end Body

end SwitchingUES.Supplement
