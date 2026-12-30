module

public import SwitchingSupplement.Proof.Exposed

/-! Dominating the derivative by a high even power on a finite subcover. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


variable {n m : ℕ} {a b c L : ℝ} {F : Finset (State n)} {x : State n} {M : Mat n ℝ}

theorem choose_power (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hL : 0 < L) :
    ∃ k : ℕ, L*a^(2*k) < c*b^(2*k) := by
  have hb := ha.trans hab
  have ht : (a/b)^2 < 1 := by
    have h : a / b < 1 := (div_lt_one hb).mpr hab
    nlinarith [div_pos ha hb]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hc hL) ht
  rw [← pow_mul,div_pow,div_lt_div_iff₀ (by positivity) hL,mul_comm _ L] at hk
  exact ⟨k,hk⟩

theorem even_abs (a : ℝ) (k : ℕ) : |a|^(2*k) = a^(2*k) := by rw [pow_mul,sq_abs,pow_mul]

theorem small_sum {k : ℕ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hL : 0 < L)
    (h : ∀ u ∈ F, changeRate u x M ≤ L ∧ (a ≤ |u ⬝ᵥ x| → changeRate u x M ≤ -c))
    (w : ∃ u ∈ F, b < |u ⬝ᵥ x|)
    (hk : ((F.card : ℝ)*L + 1)*a^(2*k) < c*b^(2*k)) :
    ∑ u ∈ F, (u ⬝ᵥ x)^(2*k) * changeRate u x M < 0 := by
  classical
  obtain ⟨v,hv,hb⟩ := w
  have r : 0 ≤ L*a^(2*k) := by positivity
  have ub (u) (hu : u ∈ F) :
      (u ⬝ᵥ x)^(2*k) * changeRate u x M ≤ L*a^(2*k) - (if v = u then c*b^(2*k) else 0) := by
    rw [← even_abs]
    obtain ⟨le,neg⟩ := h u hu
    split
    next e =>
      subst u
      have d := mul_le_mul_of_nonneg_left (neg (hab.trans hb).le)
        (show 0 ≤ |v ⬝ᵥ x|^(2*k) by positivity)
      have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hab).le hb.le (2*k)) hc.le
      linarith
    rw [sub_zero]
    by_cases p : a ≤ |u ⬝ᵥ x|
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        ((neg p).trans (neg_nonpos.mpr hc.le))) r
    rw [mul_comm]
    exact mul_le_mul le (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge p) _) (by positivity) hL.le
  apply lt_of_le_of_lt (Finset.sum_le_sum ub)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,ite_eq_left hv]
  linarith [show 0 < a^(2*k) by positivity]

theorem scale_sum (k : ℕ) (F : Finset (State n)) (M : Mat n ℝ) (r : ℝ) (x : State n) :
    (∑ u ∈ F, (u ⬝ᵥ r • x)^(2*k) * changeRate u (r • x) M) =
    r^(2*k+2) * ∑ u ∈ F, (u ⬝ᵥ x)^(2*k) * changeRate u x M := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [changeRate,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_pow,pow_add]
  ring

theorem support [NeZero n] [NeZero m] {A : Family m n} (h : UES A) :
    ∃ (k : ℕ) (F : Finset (State n)), ∀ x : State n, x ≠ 0 →
      (∃ u ∈ F, u ⬝ᵥ x ≠ 0) ∧ ∀ i,
        ∑ u ∈ F, (u ⬝ᵥ x)^(2*k) * changeRate u x (A i) < 0 := by
  obtain ⟨g,a,ha,hg⟩ := contracting h
  obtain ⟨α,L,hα,hu,hL,b⟩ := near_exposed hg ha
  obtain ⟨β,ha',hb⟩ := exists_between hu
  obtain ⟨G,hG,hw⟩ := cover g hb
  obtain ⟨k,hk⟩ := choose_power hα ha' (half_pos ha) (show 0 < (G.card:ℝ)*L+1 by positivity)
  refine ⟨k,G,?_⟩
  intro x hx
  have hn := g.normalize hx
  have hw' := hw _ hn
  constructor
  · obtain ⟨u,hu,he⟩ := hw'
    exact ⟨u,hu,fun e => by
      rw [dotProduct_smul,e,smul_zero,abs_zero] at he
      exact (hα.trans ha').not_ge he.le⟩
  intro i
  have r := small_sum (M := A i) hα ha' (half_pos ha) hL
    (fun u h => b u (hG u h) _ hn i) hw' hk
  rw [scale_sum] at r
  exact neg_of_mul_neg_right r (pow_nonneg (inv_nonneg.mpr (g.nonneg _)) _)

end SwitchingUES.Supplement.PolyLyap
