module

public import SwitchingUES.Proof.Products

/-! A complete lower test using traces alone, including reducible matrix families. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (log exp)
variable [NeZero m] [NeZero n] {q : ℝ}

theorem trace_products
    (h : ∀ k : ℕ, 0 < k → ∀ M, Reach A k M → |M.trace| ≤ n * exp (q*k))
    (l : List (Endom n)) (hne : l ≠ []) (hl : ∀ P ∈ l, P ∈ unitOps A q) :
    |SwitchedDAE.tr (Space n) l.prod| ≤ (Module.finrank ℝ (Space n) : ℝ) := by
  obtain ⟨M,hM,e⟩ := product_endpoint l hl
  rw [e,map_smul,smul_eq_mul,trace_ident,abs_mul,abs_of_pos (Real.exp_pos _),
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  rw [show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin,mul_comm]
  exact h _ (List.length_pos_iff_ne_nil.mpr hne) _ hM

theorem trace_implies_bounded
    (h : ∀ k : ℕ, 0 < k → ∀ M, Reach A k M → |M.trace| ≤ n * exp (q*k))
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, worst A k ≤ C * exp ((q+b)*k) := by
  obtain ⟨C,hC,hbound⟩ := ImpulsiveProof.trace_products_scaled
    (unitOps_bound A q) (trace_products h) (Real.exp_pos (-b)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  refine ⟨C,hC,fun k => worst_le (Nat.cast_nonneg _) ?_⟩
  intro B hB
  obtain ⟨l,hl,e⟩ := endpoint_product A q b k (M := flow B k) ⟨_,hB,rfl⟩
  have h' := hbound l hl
  rw [e,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Matrix.l2_opNorm_toEuclideanCLM,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h'
  rwa [mul_comm C]

theorem trace_cut : q < growth A ↔
    ∃ k : ℕ, 0 < k ∧ ∃ M, Reach A k M ∧ n * exp (q*k) < |M.trace| := by
  constructor
  · intro hq
    by_contra! h
    let b := (growth A-q)/2
    have hb : 0 < b := by unfold b; linarith
    obtain ⟨C,hC,h⟩ := trace_implies_bounded h hb
    obtain ⟨k,hk⟩ := exists_nat_gt (log C / b)
    have hp : (0:ℝ) < k := (div_nonneg (Real.log_nonneg hC) hb.le).trans_lt hk
    have e := (exp_growth_le A hp).trans (h k)
    rw [← Real.exp_log (zero_lt_one.trans_le hC)] at e
    rw [← Real.exp_add,Real.exp_le_exp] at e
    have f := (div_lt_iff₀ hb).mp hk
    unfold b at e f
    nlinarith
  rintro ⟨k,_,M,hM,h⟩
  exact lt_of_not_ge fun hq => h.not_ge (hM.trace_le (Nat.cast_nonneg _) hq)

end SwitchingUES
