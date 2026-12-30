module

public import SwitchingUES.Proof.FromScript
public import Mathlib.Algebra.Polynomial.Laurent

/-! Finite Fourier sums as Laurent polynomials. Highest and lowest coefficients are read before division, so no rational function field is needed. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


abbrev Series := LaurentPolynomial ℂ

def mono (i : ℤ) (a : ℂ) : Series := AddMonoidAlgebra.single i a

variable {f g : Series} {i j k : ℤ}

theorem mono_eq (i : ℤ) (a : ℂ) :
    mono i a = LaurentPolynomial.C a * LaurentPolynomial.T i :=
  LaurentPolynomial.single_eq_C_mul_T a i

@[simp] theorem mono_coeff (i j : ℤ) (a : ℂ) :
    (mono i a).coeff j = if i = j then a else 0 := by
  simp only [mono,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

@[simp] theorem mono_mul (i j : ℤ) (a b : ℂ) :
    mono i a * mono j b = mono (i+j) (a*b) := AddMonoidAlgebra.single_mul_single _ _ _ _

theorem mono_induct {P : Series → Prop} (hs : ∀ i c, P (mono i c))
    (ha : ∀ p q, P p → P q → P (p+q)) (p : Series) : P p := by
  induction p using LaurentPolynomial.induction_on with
  | h_C a => exact hs 0 a
  | h_add hp hq => exact ha _ _ hp hq
  | h_C_mul_T n a _ => rw [← mono_eq]; exact hs _ _
  | h_C_mul_T_Z n a _ => rw [← mono_eq]; exact hs _ _

theorem coeff_cmul (c : ℂ) (f : Series) (j : ℤ) :
    (LaurentPolynomial.C c * f).coeff j = c * f.coeff j := by
  rw [← LaurentPolynomial.smul_eq_C_mul,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]

theorem coeff_C (c : ℂ) (i : ℤ) :
    (LaurentPolynomial.C c).coeff i = if 0 = i then c else 0 := mono_coeff 0 i c

def rev : Series ≃ₐ[ℂ] Series := LaurentPolynomial.invert

@[simp] theorem rev_mono (i : ℤ) (c : ℂ) : rev (mono i c) = mono (-i) c := by
  simp only [mono_eq,rev,map_mul,LaurentPolynomial.invert_C,LaurentPolynomial.invert_T]

@[simp] theorem rev_coeff (f : Series) (i : ℤ) : (rev f).coeff i = f.coeff (-i) := by
  induction f using mono_induct with
  | hs j a => simp [neg_eq_iff_eq_neg]
  | ha p q hp hq => simp [hp,hq]

/-- The endpoint may itself have zero coefficient. -/
def Top (f : Series) (i : ℤ) := ∀ j, i < j → f.coeff j = 0

def Low (f : Series) (i : ℤ) := ∀ j, j < i → f.coeff j = 0

def Band (f : Series) (N : ℤ) := Top f N ∧ Low f (-N)

theorem Top.mono (h : Top f i) (he : i ≤ j) : Top f j := fun _ hk => h _ (he.trans_lt hk)

theorem Top.add (h : Top f i) (e : Top g i) : Top (f+g) i :=
  fun j hj => by simp [h _ hj,e _ hj]

theorem Top.sub (h : Top f i) (e : Top g i) : Top (f-g) i :=
  fun j hj => by simp [h _ hj,e _ hj]

theorem Top.scale (h : Top f i) (c : ℂ) : Top (c • f) i :=
  fun j hj => by rw [AddMonoidAlgebra.coeff_smul_apply,h _ hj,smul_zero]

theorem Top.sum {J : Type} (s : Finset J) (u : J → Series) (h : ∀ j ∈ s, Top (u j) i) :
    Top (∑ j ∈ s, u j) i := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j hj => h _ hj k hk

theorem Top.mul (h : Top f i) (e : Top g j) : Top (f*g) (i+j) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases u : i < a
  · rw [h _ u,zero_mul]
  rw [e _ (by omega),mul_zero]

theorem Top.product (h : Top f i) (e : Top g j) :
    (f*g).coeff (i+j) = f.coeff i * g.coeff j := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_eq_single i (by
      intro a ha hn
      have ule : a ≤ i := le_of_not_gt fun he => ha (h _ he)
      rw [e _ (by omega),mul_zero]) (by simp)]
  simp

theorem Low.top_rev (h : Low f i) : Top (rev f) (-i) :=
  fun k hk => by rw [rev_coeff,h _ (by omega)]

theorem Low.mul (h : Low f i) (e : Low g j) : Low (f*g) (i+j) := by
  intro k hk
  have a := h.top_rev.mul e.top_rev (-k) (by omega)
  rwa [← map_mul,rev_coeff,neg_neg] at a

theorem highest (hf : f ≠ 0) : ∃ i, Top f i ∧ f.coeff i ≠ 0 := by
  have he : f.coeff.support.Nonempty := Finset.nonempty_of_ne_empty fun e =>
    hf (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp e))
  refine ⟨_,fun j hj => ?_,Finsupp.mem_support_iff.mp (Finset.max'_mem _ he)⟩
  exact Finsupp.notMem_support_iff.mp fun h => hj.not_ge (Finset.le_max' _ _ h)

theorem lowest (hf : f ≠ 0) : ∃ i, Low f i ∧ f.coeff i ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := highest (show rev f ≠ 0 from (map_ne_zero_iff rev rev.injective).mpr hf)
  refine ⟨-i,fun j hj => ?_,by rwa [rev_coeff] at hn⟩
  have e := hi (-j) (by omega)
  rwa [rev_coeff,neg_neg] at e

end SwitchingUES.Waves
