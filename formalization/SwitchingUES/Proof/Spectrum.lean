module

public import SwitchingUES.Proof.Endpoints

/-! A nontrivial zero-mean observation has both signs. Cancelling a leading coefficient compares the lower pilots without division of Laurent series. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open LaurentPolynomial

variable {J : Type} [Fintype J] {R : Response J} {f g : Series} {i j : ℤ}
    {v : Pencils.Law} {t : ℝ}

theorem one_frequency (h : Top f i) (l : Low f i) : f = mono i (f.coeff i) := by
  apply LaurentPolynomial.ext
  intro j
  rw [mono_coeff]
  rcases lt_trichotomy i j with e | e | e
  · rw [ite_eq_right e.ne,h _ e]
  · subst i; rw [ite_eq_left rfl]
  · rw [ite_eq_right e.ne',l _ e]

namespace Response
theorem Equation.single_excluded {a : ℂ}
    (e : R.Equation v t (mono i a) 0) (ha : a ≠ 0) (hi : |i| ≤ R.N) : False := by
  obtain ⟨s,hs⟩ := e.exists
  have hn : ev s (mono i a) ≠ 0 := by rw [ev_mono]; exact mul_ne_zero ha (Complex.exp_ne_zero _)
  have eq : ev s (R.quad (mono i a)) = (R.B i : ℂ) * (ev s (mono i a) * ev s (mono i a)) := by
    rw [quad,map_sum,← R.diagonal,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [column,filter_mono,map_mul,ev_mono]
    ring
  rw [map_mul,denom,map_sub,ev_C,eq,zero_sub,← neg_mul,← mul_assoc] at hs
  have e' : (1 : ℂ) = (v s : ℂ)^2 * -(R.B i : ℂ) :=
    mul_right_cancel₀ (mul_ne_zero hn hn) ((one_mul _).trans hs)
  have r : (1:ℝ) = (v s)^2 * -R.B i := by exact_mod_cast e'
  exact one_pos.not_ge (r.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v s))
    (neg_nonpos.mpr (R.positive i hi).le))

theorem Possible.pos (hg : R.Possible v t g) (ht : Top g j) (hn : g.coeff j ≠ 0)
    (hz : g.coeff 0 = 0) : 0 < j := by
  rcases lt_trichotomy 0 j with e | e | e
  · exact e
  · subst j; contradiction
  obtain ⟨i,hl,hi⟩ := lowest (show g ≠ 0 from fun h => hn (by rw [h]; rfl))
  have hj : i ≤ j := le_of_not_gt fun u => hn (hl _ u)
  have hn' : (adj g).coeff (-i) ≠ 0 := by simp [hi]
  obtain ⟨b,he⟩ := hg.2
  have u := he.conj.compare he hl.top_adj ht (by omega) e.ne hn' hn
  have eq := R.unique _ _ (hg.1.conj.bound hn') (hg.1.bound hn) u.1
  rw [abs_of_pos (by omega : 0 < -i),abs_of_neg e] at eq
  have h : i = j := by omega
  subst i
  have hb := u.2.resolve_left e.not_gt
  have single := one_frequency ht hl
  rw [hb,single] at he
  exact (he.single_excluded hn (hg.1.bound hn)).elim

theorem Possible.shares (hf : R.Possible v t f) (hg : R.Possible v t g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hp : 0 < i)
    (hu : Top g j) (he : g.coeff j ≠ 0) (hj : 0 < j) : i = j := by
  obtain ⟨_,a⟩ := hf.2
  obtain ⟨_,b⟩ := hg.2
  have e := R.unique _ _ (hf.1.bound hn) (hg.1.bound he)
    (a.compare b ht hu hp hj.ne' hn he).1
  rwa [abs_of_pos hp,abs_of_pos hj] at e

theorem Possible.truncated (hf : R.Possible v t f) (hg : R.Possible v t g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hp : 0 < i)
    (he : g.coeff i = 0) :
    ∀ j : ℤ, 0 < j → g.coeff j = 0 := by
  intro j hj
  by_contra e
  obtain ⟨k,hk,hne⟩ := highest (show g ≠ 0 from fun h => e (by rw [h]; rfl))
  have h : j ≤ k := le_of_not_gt fun u => e (hk _ u)
  have a := hf.shares hg ht hn hp hk hne (by omega)
  subst k
  exact hne he

end Response
end SwitchingUES.Waves
