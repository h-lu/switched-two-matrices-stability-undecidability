module

public import SwitchingSupplement.Proof.Model
public import SwitchingUES.Proof.Metric

/-! Continuity of rational pair evaluation. Generate common simplifier lemmas in just one module for duplicate-free independent replay. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement

variable {p : ℕ}

theorem Pair.cont (P : Pair p) (j) : Continuous fun s => P.eval s j := by
  by_cases h : j = 0
  · simp only [eval,h,ite_true]
    exact continuous_const
  apply continuous_matrix
  intro i k
  simp only [eval,h,ite_false,Matrix.map_apply,Aff.eval]
  fun_prop

attribute [local simp] Quad.mk.congr_simp

end SwitchingUES.Supplement
