module

public import SwitchingSupplement.Proof.LieBlock

/-! Drift on the original and supplementary coordinates, and its nonzero trace. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

variable (S : Body I O)

theorem aux_zero : (drift S).mulVec (pin aux) = 0 ∧ (drift S).transpose.mulVec (pin aux) = 0 := by
  constructor <;> rw [col] <;> ext i <;> rcases i with _|_|_ <;>
    simp [drift,embed,aux,pin]

theorem on_damped {i : Full I O} (e : ∃ l, i = Sum.inr (Sum.inr l)) :
    (drift S).mulVec (pin i) = -pin i ∧ (drift S).transpose.mulVec (pin i) = -pin i := by
  obtain ⟨l,rfl⟩ := e
  constructor <;> rw [col] <;> ext j <;> rcases j with _|_|_ <;>
    simp [drift,embed,pin,eq_comm]

theorem drift_on (x : Vec I) :
    (drift S).mulVec (embed x) = embed ((initial S).mulVec x) := by
  ext i
  rcases i with _|_|_
  all_goals simp [drift,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,embed,pin]

theorem drift_T_on (x : Vec I) :
    (drift S).transpose.mulVec (embed x) = embed ((initial S).transpose.mulVec x) := by
  ext i
  rcases i with _|_|_
  all_goals simp [drift,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,embed]

omit [Fintype I] [Fintype O] in
def extend (O : Type) : Vec I →ₗ[ℝ] Vec (Full I O) where
  toFun := embed
  map_add' := by intros; ext i; cases i <;> simp [embed]
  map_smul' := by intros; ext i; cases i <;> simp [embed]

omit [Fintype I] [Fintype O] in
theorem extend_pin (i : I) : (extend O) (pin i) = pin (orig i) := by
  change embed (pin i) = _
  ext j
  cases j <;> simp [pin,embed,orig]

theorem nonzero_trace (s : (initial S).transpose = -initial S) : (drift S).trace ≠ 0 := by
  have d (i : I) : initial S i i = 0 := by
    have h : initial S i i = - initial S i i := Matrix.ext_iff.mpr s i i
    linarith
  simp [drift,Matrix.trace,Fintype.sum_sum_type,embed,d,pin]
  linarith [show (0:ℝ) ≤ (Fintype.card (Z O × Bool) : ℝ) by positivity]

end SwitchingUES.Supplement.Tag
