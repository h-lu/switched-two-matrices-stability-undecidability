module

public import SwitchingUES.Proof.Products

/-! Entry sums bound the Euclidean operator norm with an explicit dimension factor. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

def size (M : Mat n ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem size_nonneg (M : Mat n ℝ) : 0 ≤ size M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem entry_le (M : Mat n ℝ) (i j : Fin n) : |M i j| ≤ ‖M‖ := by
  let v : Space n := PiLp.single 2 j 1
  let Y := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M
  have h := (PiLp.norm_apply_le (Y v) i).trans (Y.le_opNorm v)
  simpa only [Y,v,Matrix.ofLp_toEuclideanCLM,PiLp.ofLp_single,Matrix.mulVec_single_one,
    Matrix.col_apply,PiLp.norm_single,norm_one,mul_one,Matrix.l2_opNorm_toEuclideanCLM,
    Real.norm_eq_abs,abs_one] using! h

theorem size_le (M : Mat n ℝ) : size M ≤ (n:ℝ)^2 * ‖M‖ := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖M‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry_le M i j
    _ = _ := by simp [sq,mul_assoc]

theorem euclidean_le (v : Space n) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  rw [sq (∑ i, ‖v i‖),Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) hi) (norm_nonneg _)

theorem norm_le_size (M : Mat n ℝ) : ‖M‖ ≤ size M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (size_nonneg M)
  intro v
  refine (euclidean_le _).trans ?_
  rw [size,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_apply,dotProduct,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,Matrix.row_apply,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)

theorem convex_trace (z : ℝ) : Convex ℝ {M : Mat n ℝ | |M.trace| ≤ z} := by
  intro M hM N hN a b ha hb e
  change |M.trace| ≤ z at hM
  change |N.trace| ≤ z at hN
  change |Matrix.trace _| ≤ z
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hM ha)
    (mul_le_mul_of_nonneg_left hN hb)).trans_eq (by rw [← add_mul,e,one_mul])

theorem trace_close {M N : Mat n ℝ} {u : ℝ} (h : ‖M-N‖ ≤ u) :
    |M.trace| ≤ |N.trace| + n * u := by
  have he := (trace_norm (M-N)).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [Matrix.trace_sub] at he
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans he)

end SwitchingUES
