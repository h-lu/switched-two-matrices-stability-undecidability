module

public import SwitchingUES.Proof.Vanishing

/-! Local changes of variable on the circle and a polynomial test for the orientation column. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Polynomial
variable {f : Series} {t : ℝ} {m n : ℕ} {p : Polynomial ℂ}

theorem D_eval (f : Series) (p : Polynomial ℂ) :
    D (aeval f p) = D f * aeval f (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,← LaurentPolynomial.C_eq_algebraMap,D_c,derivative_C,map_zero,mul_zero]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,derivative_add,map_add,mul_add]
  | monomial k a ih =>
    rw [pow_succ,← mul_assoc,map_mul,D_mul,aeval_X,ih,derivative_mul (g := X),
      derivative_X,mul_one,map_add,map_mul (aeval f) _ X,aeval_X]
    ring

theorem van_poly (e : ev t (D f) ≠ 0) (h : Van t m (aeval f p)) (hm : p.natDegree < m) :
    p = 0 := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
    have hu : derivative p = 0 := by
      by_cases u : p.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero u, derivative_C]
      have v := (van_succ.mp h).2
      rw [D_eval] at v
      exact ih (v.cancel e) (lt_of_lt_of_le (natDegree_derivative_lt u) (by omega))
    have c := eq_C_of_derivative_eq_zero hu
    have b := h.eval (Nat.succ_pos _)
    rw [c,aeval_C,← LaurentPolynomial.C_eq_algebraMap,ev_C] at b
    rw [c,b,map_zero]

def test (d : ℕ) (p : Polynomial ℂ) := (X^2-1)*derivative p - C (d:ℂ)*(X*p)

theorem test_degree (d : ℕ) (p : Polynomial ℂ) : (test d p).natDegree ≤ p.natDegree+2 := by
  unfold test
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · apply le_trans natDegree_mul_le
    have a := natDegree_sub_le ((X : Polynomial ℂ)^2) 1
    simp at a
    have h := natDegree_derivative_le p
    omega
  · apply le_trans (natDegree_C_mul_le _ _)
    apply le_trans natDegree_mul_le
    rw [natDegree_X]
    omega

private theorem leading_one (p : Polynomial ℂ) (j : ℕ) :
    (X^2 * derivative p).coeff (j+1) = p.coeff j * (j:ℂ) := by
  rw [sq,mul_assoc,coeff_X_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem test_zero {d : ℕ} (h : p.natDegree < d) (e : test d p = 0) : p = 0 := by
  by_contra hn
  have u := congrArg (fun f : Polynomial ℂ => f.coeff (p.natDegree + 1)) e
  change (test d p).coeff _ = _ at u
  rw [test,sub_mul,one_mul,coeff_sub,coeff_sub,leading_one,coeff_C_mul,coeff_X_mul,
    coeff_eq_zero_of_natDegree_lt (show (derivative p).natDegree < p.natDegree+1 from
      by have := natDegree_derivative_le p; omega),coeff_natDegree,coeff_zero,sub_zero,
    sub_eq_zero,mul_comm (d:ℂ)] at u
  exact h.ne (by exact_mod_cast mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hn) u)

private theorem remove_high (c w : Series) (hc : D c = -w) (hw : D w = c)
    (he : c^2 + w^2 = 1) (p : Polynomial ℂ) (a : ℂ) (d : ℕ) :
    w * D (aeval c p + a • w^(d+1)) -
      LaurentPolynomial.C ((d+1:ℕ) : ℂ) * (c * (aeval c p + a • w^(d+1))) =
      aeval c (test (d+1) p) := by
  rw [map_add,map_smul,D_eval,hc,D_pow,hw,test,map_sub,map_mul,map_sub,map_pow,aeval_X,
    map_one,map_mul,aeval_C,← LaurentPolynomial.C_eq_algebraMap,map_mul,aeval_X,
    show c ^ 2 - 1 = -(w ^ 2) by linear_combination he]
  simp only [LaurentPolynomial.smul_eq_C_mul,pow_succ w d]
  ring

theorem separate (c w : Series) (hc : D c = -w) (hw : D w = c)
    (he : c^2 + w^2 = 1) (h0 : ev t w ≠ 0) (a : ℂ)
    {d : ℕ} (hd : p.natDegree + 2 < d)
    (h : Van t (d+1) (w * (aeval c p + a • w^(d+2)))) :
    p = 0 ∧ a = 0 := by
  have u := h.cancel h0
  have e := (((van_succ.mp u).2).mul_start w).sub
    (((u.mono (show d ≤ d+1 by omega)).mul_start c).mul_start
      (LaurentPolynomial.C (((d+1+1):ℕ):ℂ)))
  rw [remove_high c w hc hw he] at e
  have b := van_poly (by rw [hc,map_neg]; exact neg_ne_zero.mpr h0) e
    ((test_degree _ _).trans_lt hd)
  have l := test_zero (by omega : p.natDegree < d+1+1) b
  have r := u.eval (Nat.succ_pos _)
  rw [l,map_zero,zero_add,ev_smul,map_pow] at r
  exact ⟨l,(mul_eq_zero.mp r).resolve_right (pow_ne_zero _ h0)⟩

end SwitchingUES.Waves
