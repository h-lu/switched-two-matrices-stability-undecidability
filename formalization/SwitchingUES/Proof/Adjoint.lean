module

public import SwitchingUES.Proof.Picard

/-! Adjoint conservation and uniqueness on every bounded initial interval. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

def applyTo (v : State n) : Mat n ℝ →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.mulVec v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }

theorem mv_derivative (v : State n) {P : Mat n ℝ} (h : HasDerivAt Φ P t) :
    HasDerivAt (fun x => (Φ x).mulVec v) (P.mulVec v) t :=
  (applyTo v).hasFDerivAt.comp_hasDerivAt _ h

theorem mv_ac (v : State n) (h : AbsolutelyContinuousOnInterval Φ s t) :
    AbsolutelyContinuousOnInterval (fun x => (Φ x).mulVec v) s t :=
  (applyTo v).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem index_derivative {x : ℝ → State n} {v : State n} (h : HasDerivAt x v t) (i : Fin n) :
    HasDerivAt (fun r => x r i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt _ h

theorem index_ac {x : ℝ → State n} (h : AbsolutelyContinuousOnInterval x s t) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun r => x r i) s t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem sum_ac {ι : Type} (a : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ a, AbsolutelyContinuousOnInterval (f i) s t) :
    AbsolutelyContinuousOnInterval (fun r => ∑ i ∈ a, f i r) s t := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using const_ac (0:ℝ) s t
  | @insert i a e ih =>
    simp only [Finset.sum_insert e]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj =>
      h j (Finset.mem_insert_of_mem hj)))

/-- The transpose of its evolution acts as an inverse. -/
def adjointLaw (B : ℝ → Mat n ℝ) (t : ℝ) := -(B t).transpose

theorem norm_transpose (M : Mat n ℝ) : ‖M.transpose‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]

theorem Coeff.adjoint (hb : Coeff B K) : Coeff (adjointLaw B) K := by
  have h : Continuous (fun M : Mat n ℝ => -M.transpose) :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.continuous_of_finiteDimensional.neg
  refine ⟨hb.nonneg,h.measurable.comp_aemeasurable hb.meas,?_⟩
  simpa only [adjointLaw,norm_neg,norm_transpose] using! hb.bound

variable {x y : ℝ → State n}

theorem conserve (ht : 0 ≤ t)
    (hx : AbsolutelyContinuousOnInterval x 0 t)
    (hy : AbsolutelyContinuousOnInterval y 0 t)
    (hxd : ∀ᵐ r ∂volume, r ∈ Icc 0 t → HasDerivAt x ((B r).mulVec (x r)) r)
    (hyd : ∀ᵐ r ∂volume, r ∈ Icc 0 t → HasDerivAt y ((adjointLaw B r).mulVec (y r)) r) :
    y t ⬝ᵥ x t = y 0 ⬝ᵥ x 0 := by
  have hac : AbsolutelyContinuousOnInterval (fun r => y r ⬝ᵥ x r) 0 t :=
    sum_ac Finset.univ (f := fun i r => y r i * x r i)
      fun i _ => (index_ac hy i).mul (index_ac hx i)
  have hd : ∀ᵐ r ∂volume, r ∈ uIcc 0 t →
      HasDerivAt (fun r => y r ⬝ᵥ x r) 0 r := by
    rw [uIcc_of_le ht]
    filter_upwards [hxd,hyd] with r dx dy
    intro hr
    let v := (adjointLaw B r).mulVec (y r)
    let w := (B r).mulVec (x r)
    have z : v ⬝ᵥ x r + y r ⬝ᵥ w = 0 := by
      unfold v w adjointLaw
      rw [Matrix.neg_mulVec, Matrix.mulVec_transpose,neg_dotProduct,
        Matrix.dotProduct_mulVec,neg_add_cancel]
    unfold dotProduct at z
    rw [← Finset.sum_add_distrib] at z
    conv => arg 2; rw [← z]
    exact HasDerivAt.fun_sum (A := fun i r => y r i * x r i)
      (fun i _ => (index_derivative (dy hr) i).fun_mul (index_derivative (dx hr) i))
  obtain ⟨c,hc⟩ := hac.const_of_ae_hasDerivAt_zero hd
  exact (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm

variable [NeZero n]

namespace Coeff

theorem solves (hb : Coeff B K) (v : State n) :
    Solves B (fun t => (flow B t).mulVec v) := by
  refine ⟨fun t ht => mv_ac v (hb.flow_ac ht),?_⟩
  filter_upwards [hb.flow_deriv] with t ht
  rw [Matrix.mulVec_mulVec]
  exact mv_derivative v ht

theorem recover (hb : Coeff B K) (ht : 0 ≤ t)
    (hx : AbsolutelyContinuousOnInterval x 0 t)
    (hd : ∀ᵐ r ∂volume, r ∈ Icc 0 t → HasDerivAt x ((B r).mulVec (x r)) r) :
    (flow (adjointLaw B) t).transpose.mulVec (x t) = x 0 := by
  funext i
  let v : State n := Pi.single i 1
  obtain ⟨hy,dh⟩ := hb.adjoint.solves v
  have he := conserve ht hx (hy t ht) hd
    ((ae_time.mp dh).mono fun _ h hu => h hu.1)
  rw [hb.adjoint.flow_zero,Matrix.one_mulVec] at he
  have e : v ⬝ᵥ (flow (adjointLaw B) t).transpose.mulVec (x t) = v ⬝ᵥ x 0 := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    exact he
  simpa [v,single_dotProduct] using e

theorem reverse (hb : Coeff B K) (ht : 0 ≤ t) :
    (flow (adjointLaw B) t).transpose * flow B t = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨hx,hd⟩ := hb.solves (Pi.single i 1)
  rw [← Matrix.mulVec_mulVec, hb.recover ht (hx t ht)
    ((ae_time.mp hd).mono fun _ h hu => h hu.1),hb.flow_zero]

theorem unique (hb : Coeff B K) (ht : 0 ≤ t)
    (hx : AbsolutelyContinuousOnInterval x 0 t)
    (hd : ∀ᵐ r ∂volume, r ∈ Icc 0 t → HasDerivAt x ((B r).mulVec (x r)) r) :
    x t = (flow B t).mulVec (x 0) := by
  rw [← hb.recover ht hx hd,Matrix.mulVec_mulVec,mul_eq_one_comm.mp (hb.reverse ht),
    Matrix.one_mulVec]

theorem transition (hb : Coeff B K) : Transition B (flow B) :=
  ⟨hb.flow_zero,hb.solves,fun _ hx t ht => hb.unique ht (hx.1 t ht)
    ((ae_time.mp hx.2).mono fun _ h hu => h hu.1)⟩

theorem lower (hb : Coeff B K) (ht : 0 ≤ t) :
    Real.exp (-(K*t)) ≤ ‖flow B t‖ := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    (1:ℝ) = ‖flow B t * (flow (adjointLaw B) t).transpose‖ := by
      rw [mul_eq_one_comm.mp (hb.reverse ht),norm_one]
    _ ≤ ‖flow B t‖ * ‖(flow (adjointLaw B) t).transpose‖ := norm_mul_le _ _
    _ ≤ _ := by rw [norm_transpose]; gcongr; exact hb.adjoint.flow_norm ht

theorem flow_eq (hb : Coeff B K) (h : Transition B Φ) (ht : 0 ≤ t) :
    Φ t = flow B t := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have e := hb.transition.2.2 _ (h.2.1 (Pi.single j 1)) t ht
  simpa only [h.1,Matrix.one_mulVec] using e

end Coeff

theorem has_transition (h : Listed A B ∨ Hull A B) : ∃ Φ, Transition B Φ :=
  ⟨_,(hull_cap (h.elim listedHull id)).transition⟩

end SwitchingUES
