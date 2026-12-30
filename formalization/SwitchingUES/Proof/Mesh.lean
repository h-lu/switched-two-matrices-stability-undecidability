module

public import SwitchingUES.Proof.Grid
public import SwitchingUES.Proof.TraceCut
public import SwitchingUES.Proof.Size
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational error bounds at integer horizons. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

def tol (R N k : ℕ) : ℚ :=
  ((R:ℚ)*N)^2 * (3:ℚ)^(R*N) / k

variable {R N k : ℕ} {M : Mat n ℝ}

theorem tol_bound (R N : ℕ) (hk : 0 < k) :
    gridError R (N/(k:ℝ)) k ≤ (tol R N k : ℝ) := by
  have hp : (k:ℝ) ≠ 0 := by positivity
  rw [gridError,mul_div_cancel₀ _ hp]
  have e : exp ((R:ℝ)*N) ≤ (3:ℝ)^(R*N) := by
    rw [show (R:ℝ)*N = (↑(R*N):ℝ) * 1 by simp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  unfold tol
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left e (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem tol_lim (R N : ℕ) :
    Tendsto (fun k : ℕ => (tol R N k : ℝ)) atTop (𝓝 0) := by
  simp only [tol,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

variable [NeZero n]

theorem forward_grid (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) (hN : 0 < N) (hk : 0 < k)
    (h : Reach A N M) : ∃ V ∈ convexHull ℝ (grid A (N/(k:ℝ)) k),
    ‖M - V‖ ≤ (tol R N k : ℝ) := by
  obtain ⟨B,hB,rfl⟩ := h
  have hstep : 0 < (N:ℝ) / k := by positivity
  obtain ⟨V,hV,e⟩ := flow_grid (listedHull hB) (Nat.cast_nonneg R) ha hstep k
  have e' := e.trans (tol_bound R N hk)
  rw [mul_div_cancel₀ _ (by positivity)] at e'
  exact ⟨V,hV,e'⟩

variable [NeZero m]

theorem reverse_grid (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) (hN : 0 < N) (hk : 0 < k)
    (h : M ∈ grid A (N/(k:ℝ)) k) :
    ∃ U, Reach A N U ∧ ‖U - M‖ ≤ (tol R N k : ℝ) := by
  obtain ⟨U,hU,e⟩ := grid_flow (Nat.cast_nonneg R) ha (by positivity) h
  rw [mul_div_cancel₀ _ (by positivity)] at hU
  exact ⟨U,hU,e.trans (tol_bound _ _ hk)⟩

theorem grid_bound (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) (hN : 0 < N) (hk : 0 < k) {z : ℝ}
    (h : ∀ M ∈ grid A (N/(k:ℝ)) k, size M ≤ z) :
    worst A N ≤ z + (tol R N k : ℝ) := by
  apply worst_le (Nat.cast_nonneg _)
  intro B hb
  obtain ⟨V,hV,e⟩ := forward_grid ha hN hk (M := flow B N) ⟨_,hb,rfl⟩
  have hsub : grid A (N/(k:ℝ)) k ⊆ Metric.closedBall 0 z :=
    fun M hm => by simpa using (norm_le_size M).trans (h M hm)
  have hv : ‖V‖ ≤ z := by simpa using convexHull_min hsub (convex_closedBall _ _) hV
  exact (norm_le_norm_add_norm_sub' _ V).trans (add_le_add hv e)

theorem grid_size (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) (hN : 0 < N) (hk : 0 < k)
    (h : M ∈ grid A (N/(k:ℝ)) k) :
    size M ≤ (n:ℝ)^2 * (worst A N + (tol R N k : ℝ)) := by
  obtain ⟨U,hU,e⟩ := reverse_grid ha hN hk h
  rw [norm_sub_rev] at e
  exact (size_le M).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_add_norm_sub' _ U).trans (add_le_add (hU.norm (Nat.cast_nonneg _)) e))
      (sq_nonneg _))

theorem strict_horizon {q : ℝ} (h : growth A < q) (d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, 0 < N ∧ d * worst A N < exp (q*N) := by
  obtain ⟨u,hu,hq⟩ := exists_between h
  obtain ⟨C,hc,hb⟩ := growth_bound hu
  obtain ⟨N,hn⟩ := exists_nat_gt (max 0 (Real.log (d*C)/(q-u)))
  have hn' := (le_max_left _ _).trans_lt hn
  refine ⟨N,by exact_mod_cast hn',?_⟩
  have hn'' := (div_lt_iff₀ (sub_pos.mpr hq)).mp ((le_max_right _ _).trans_lt hn)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb _ hn'.le) hd.le) ?_
  rw [← mul_assoc,← Real.exp_log (mul_pos hd hc),← Real.exp_add,Real.exp_lt_exp]
  linarith

end SwitchingUES
