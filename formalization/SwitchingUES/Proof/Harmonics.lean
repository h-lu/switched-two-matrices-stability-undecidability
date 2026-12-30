module

public import SwitchingUES.Proof.JetRank

/-! Frequency symbols of the force and the state. Relating the jet representation, Fourier representation and plane rotations uses the same force multiplier. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open LaurentPolynomial

def tone (j : ℤ) : Jet := fun k => freq j ^ k

@[simp] theorem freq_sq (j : ℤ) : freq j ^ 2 = -(j:ℂ)^2 := by
  simp [freq,mul_pow,Complex.I_sq]

def jets (t : ℝ) (f : Series) : Jet := fun k => ev t (filterBy (fun j => freq j ^ k) f)

theorem jets_mono (t : ℝ) (i : ℤ) (a : ℂ) :
    jets t (mono i a) = ev t (mono i a) • tone i := by
  funext k
  simp only [jets,filter_mono,ev_mono,Pi.smul_apply,smul_eq_mul,tone]; ring

@[simp] theorem jets_add (t : ℝ) (f g : Series) :
    jets t (f+g) = jets t f + jets t g := by
  funext i
  simp [jets]

theorem filter_id (f : Series) : filterBy (fun _ => 1) f = f := by
  apply LaurentPolynomial.ext
  simp

@[simp] theorem jets_zero (t : ℝ) (f : Series) : jets t f 0 = ev t f := by
  simp [jets,filter_id]

theorem jets_shift (t : ℝ) (f : Series) : shift (jets t f) = jets t (D f) := by
  funext k
  unfold shift jets
  congr 1
  apply LaurentPolynomial.ext
  intro j
  rw [filter_coeff,filter_coeff,coeff_D,pow_succ,mul_assoc]

theorem jet_symbol (L : Jet →ₗ[ℂ] ℂ) (t : ℝ) (f : Series) :
    L (jets t f) = ev t (filterBy (fun j => L (tone j)) f) := by
  induction f using mono_induct with
  | hs i a => rw [jets_mono,map_smul,smul_eq_mul,filter_mono,ev_mono,ev_mono]; ring
  | ha p q hp hq => rw [jets_add,map_add,hp,hq,map_add,map_add]

variable {n : ℕ}
namespace Bank
variable (U : Bank n)

def mu (j : ℤ) := U.force (tone j)
def push := filterBy U.mu

theorem tune_tone (s : Finset (Fin n)) (j : ℤ) (k : ℕ) :
    U.tune s k (tone j) = freq j ^ k * ∏ i ∈ s, ((U.gap i j : ℂ) / (U.w i : ℂ)^2) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [tone]
  | @insert i s hi ih =>
    rw [U.tune_cons hi,ih,ih,Finset.prod_insert hi,pow_add,freq_sq]
    rw [gap]; push_cast
    field_simp [U.cw]; ring

theorem mu_ne {j : ℤ} (h : |j| ≤ (U.N : ℤ)) : U.mu j ≠ 0 := by
  rw [mu,force,U.tune_tone,pow_zero,one_mul]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (U.gap_pos i h).ne') (pow_ne_zero _ (U.cw _))

theorem state_tone {j : ℤ} (h : |j| ≤ (U.N : ℤ)) (a : Ax n) :
    U.state (tone j) a = U.W a j * U.mu j := by
  rcases a with ⟨i,b⟩
  have hn := Complex.ofReal_ne_zero.mpr (U.gap_pos i h).ne'
  have e : U.mu j = (U.gap i j : ℂ) / (U.w i : ℂ)^2 *
      ∏ k ∈ Finset.univ.erase i, ((U.gap k j : ℂ) / (U.w k : ℂ)^2) := by
    rw [mu,force,tune_tone,pow_zero,one_mul,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  cases b
  · rw [state_f,tune_tone,pow_one,e]
    simp only [W,Bool.false_eq_true,ite_false]
    field_simp
  · rw [state_t,tune_tone,pow_zero,one_mul,e]
    simp only [W,ite_true]
    field_simp [U.cw]

theorem force_eval (t : ℝ) (f : Series) : U.force (jets t f) = ev t (U.push f) :=
  jet_symbol _ _ _

theorem state_eval (t : ℝ) {f : Series} (h : Band f U.N) (a : Ax n) :
    U.state (jets t f) a = ev t (U.response.column (U.push f) a) := by
  change U.coord a (jets t f) = _
  rw [jet_symbol]
  congr 1
  apply LaurentPolynomial.ext
  intro j
  change U.state (tone j) a * f.coeff j = U.W a j * (U.mu j * f.coeff j)
  by_cases e : f.coeff j = 0
  · rw [e,mul_zero,mul_zero,mul_zero]
  rw [state_tone U (h.bound e),mul_assoc]

theorem push_band {f : Series} (h : Band f U.N) : Band (U.push f) U.N :=
  ⟨h.1.filter _,h.2.filter _⟩

theorem push_inj {f g : Series} (hf : Band f U.N) (hg : Band g U.N) (h : U.push f = U.push g) :
    f = g := by
  apply LaurentPolynomial.ext
  intro j
  by_cases e : |j| ≤ (U.N:ℤ)
  · exact mul_left_cancel₀ (U.mu_ne e) (congrArg (fun p : Series => p.coeff j) h)
  rw [not_ne_iff.mp (fun he => e (hf.bound he)),not_ne_iff.mp (fun he => e (hg.bound he))]

end Bank
end SwitchingUES.Waves
