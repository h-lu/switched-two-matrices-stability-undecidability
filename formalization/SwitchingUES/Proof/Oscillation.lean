module

public import SwitchingUES.Proof.Waves

/-! Time evaluation and uniqueness on any open neighborhood. The proof differentiates finite sums only. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


variable {f g : Series} {i j k : ℤ}

def filterBy (a : ℤ → ℂ) : Series →ₗ[ℂ] Series where
  toFun p := AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset p.coeff.support
    (fun j => a j * p.coeff j) (fun j e => Finsupp.mem_support_iff.mpr
      (fun h => e (by rw [h,mul_zero])))
  map_add' p q := by
    apply LaurentPolynomial.ext
    intro j
    simp [mul_add]
  map_smul' r p := by
    apply LaurentPolynomial.ext
    intro j
    simp [mul_left_comm]

@[simp] theorem filter_coeff (a : ℤ → ℂ) (f : Series) (j : ℤ) :
    (filterBy a f).coeff j = a j * f.coeff j := rfl

@[simp] theorem filter_mono (a : ℤ → ℂ) (i : ℤ) (c : ℂ) :
    filterBy a (mono i c) = mono i (a i * c) := by
  apply LaurentPolynomial.ext
  intro j
  by_cases h : i = j <;> simp [h]

theorem Top.filter (hf : Top f i) (a : ℤ → ℂ) : Top (filterBy a f) i :=
  fun j hj => by simp [hf _ hj]

theorem Low.filter (hf : Low f i) (a : ℤ → ℂ) : Low (filterBy a f) i :=
  fun j hj => by simp [hf _ hj]

def freq (j : ℤ) : ℂ := j * Complex.I
def D := filterBy freq

@[simp] theorem coeff_D (f : Series) (j : ℤ) : (D f).coeff j = freq j * f.coeff j := rfl

def unit (t : ℝ) : ℂˣ := Units.mk0 (Complex.exp (Complex.I * t)) (Complex.exp_ne_zero _)
def ev (t : ℝ) : Series →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id _) (unit t)

@[simp] theorem ev_mono (t : ℝ) (j : ℤ) (c : ℂ) :
    ev t (mono j c) = c * Complex.exp (freq j * t) := by
  rw [mono_eq,ev,LaurentPolynomial.eval₂_C_mul_T,Units.val_zpow_eq_zpow_val,
    freq,mul_assoc,Complex.exp_int_mul]
  rfl

@[simp] theorem ev_C (t : ℝ) (c : ℂ) : ev t (LaurentPolynomial.C c) = c :=
  LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem ev_smul (t : ℝ) (c : ℂ) (f : Series) :
    ev t (c • f) = c * ev t f := by rw [LaurentPolynomial.smul_eq_C_mul,map_mul,ev_C]

theorem deriv_ev (f : Series) (t : ℝ) :
    HasDerivAt (fun r => ev r f) (ev t (D f)) t := by
  induction f using mono_induct with
  | hs j a =>
    simp only [D,filter_mono,ev_mono]
    have e := (((hasDerivAt_id' t).ofReal_comp.const_mul (freq j)).cexp).const_mul a
    convert e using 1
    simp only [Complex.ofReal_one]; ring
  | ha p q hp hq =>
    simp only [map_add]
    exact hp.add hq

theorem cont_ev (f : Series) : Continuous (fun t => ev t f) :=
  continuous_iff_continuousAt.mpr fun t => (deriv_ev f t).continuousAt

theorem D_mul (f g : Series) : D (f*g) = D f * g + f * D g := by
  induction f using mono_induct with
  | hs i a =>
    induction g using mono_induct with
    | hs j b =>
      apply LaurentPolynomial.ext
      intro k
      simp only [D,filter_mono,mono_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mono_coeff]
      by_cases h : i+j = k
      · subst k; simp [freq]
        ring
      simp [h]
    | ha p q hp hq => rw [mul_add,map_add,hp,hq,map_add]; ring
  | ha p q hp hq => rw [add_mul,map_add,hp,hq,map_add]; ring

theorem ev_unique {t : ℝ} (he : ∀ᶠ r in 𝓝 t, ev r f = 0) : f = 0 := by
  suffices ∀ s : Finset ℤ, ∀ p : Series, p.coeff.support ⊆ s →
      (∀ᶠ r in 𝓝 t, ev r p = 0) → p = 0 from this _ _ (Finset.Subset.refl _) he
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p hp _
    apply LaurentPolynomial.ext
    intro j
    exact Finsupp.notMem_support_iff.mp (fun hj => Finset.notMem_empty j (hp hj))
  | @insert i s hi ih =>
    intro p hp hz
    let q := D p - freq i • p
    have eq (j) : q.coeff j = (freq j - freq i) * p.coeff j := by
      simp [q,sub_mul]
    have hq : q.coeff.support ⊆ s := by
      intro j hj
      have hn := Finsupp.mem_support_iff.mp hj
      rw [eq] at hn
      exact (Finset.mem_insert.mp (hp (Finsupp.mem_support_iff.mpr
        (right_ne_zero_of_mul hn)))).resolve_left (fun e => hn (by rw [e,sub_self,zero_mul]))
    have hqz : q = 0 := by
      apply ih q hq
      filter_upwards [eventually_eventually_nhds.mpr hz] with r hr
      have hd : HasDerivAt (fun _ => (0:ℂ)) (ev r (D p)) r :=
        (deriv_ev p r).congr_of_eventuallyEq (hr.mono fun _ h => h.symm)
      unfold q
      rw [map_sub,ev_smul,hr.self_of_nhds,hd.unique (hasDerivAt_const _ _),mul_zero,sub_zero]
    have ep : p = mono i (p.coeff i) := by
      apply LaurentPolynomial.ext
      intro j
      rw [mono_coeff]
      split
      · subst j; rfl
      rename_i ne
      have e := eq j
      rw [hqz,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr (fun h =>
        ne (by exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero h.symm :
          (i:ℂ) = (j:ℂ)))))
    have e := hz.self_of_nhds
    rw [ep,ev_mono] at e
    rw [ep,(mul_eq_zero.mp e).resolve_right (Complex.exp_ne_zero _)]
    exact AddMonoidAlgebra.single_zero _

end SwitchingUES.Waves
