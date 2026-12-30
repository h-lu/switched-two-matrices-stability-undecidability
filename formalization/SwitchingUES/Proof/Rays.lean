module

public import SwitchingUES.Proof.TensorTransition

/-! Polyhomogeneous coefficient pairing, rational readouts and the two real powers. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils

variable [Fintype I]

def cx (x : Vec I) (i : I) : ℂ := x i

def Ray (G : Set (QPoly I)) (x : Vec I) :=
  ∀ p ∈ G, ∀ z : ℂ, eval (z • cx x) (ofRat p) = 0

theorem along_ray (x : Vec I) (p : RingOf I) :
    ∃ f : Polynomial ℂ, (∀ z : ℂ, f.eval z = eval (z • cx x) p) ∧
      ∀ n, f.coeff n = moment (power n x) p := by
  induction p using word_induct with
  | hw m w =>
    refine ⟨Polynomial.monomial m (power m x w : ℂ),fun z => ?_,fun n => ?_⟩
    · simp [Polynomial.eval_monomial,eval_word,cx,Finset.prod_mul_distrib,power,mul_comm]
    rw [Polynomial.coeff_monomial,Finsupp.single_apply]
    by_cases e : m = n
    · subst n
      rw [ite_eq_left rfl,(symm_power m x).read]
    rw [ite_eq_right e,moment_grade _ e]
  | hs c p hp =>
    obtain ⟨f,hf,he⟩ := hp
    exact ⟨c • f,fun z => by
      rw [Polynomial.eval_smul,hf,← C_mul',map_mul,eval_C,smul_eq_mul],
      fun n => by rw [map_smul,← he]; simp⟩
  | ha p q hp hq =>
    obtain ⟨f,hf,he⟩ := hp
    obtain ⟨g,hg,hd⟩ := hq
    exact ⟨f+g,fun z => by rw [Polynomial.eval_add,hf,hg,map_add],
      fun n => by rw [Polynomial.coeff_add,he,hd,map_add]⟩

theorem Ray.row_zero {G : Set (QPoly I)} {x : Vec I} (hx : Ray G x)
    {p : QPoly I} (hp : p ∈ G) (q : QPoly I) (n : ℕ) :
    row n (q*p) (power n x) = 0 := by
  obtain ⟨f,hf,hc⟩ := along_ray x (ofRat (q*p))
  have he : f = 0 := Polynomial.funext fun z => by
    rw [hf,map_mul,map_mul,hx _ hp z,mul_zero,Polynomial.eval_zero]
  apply Complex.ofReal_eq_zero.mp
  rw [row_eq,← hc,he,Polynomial.coeff_zero]

def pairAvg (n : ℕ) (x y : Vec I) :=
  (2 : ℝ)⁻¹ • (power n x + power n y)

def Flip (σ : I → ℚ) (x y : Vec I) := ∀ i, y i = (σ i : ℝ) * x i

theorem average_rows {G : Set (QPoly I)} {σ : I → ℚ} {x y : Vec I}
    (hx : Ray G x) (hy : Ray G y) (he : Flip σ x y)
    (hs : ∀ i, complexSigns σ i * complexSigns σ i = 1) (n : ℕ) :
    Constraints G σ (pairAvg n x y) := by
  refine ⟨fun w u h => ?_,fun w => ?_,fun p hp q => ?_⟩
  · simp only [pairAvg,Pi.smul_apply,Pi.add_apply,(symm_power n x) w u h,(symm_power n y) w u h]
  · have a (i) : (σ i : ℝ) * σ i = 1 := by
      have e := hs i
      unfold complexSigns at e
      exact_mod_cast e
    have e (w : Tuple n I) : power n y w = (flipSign σ w : ℝ) * power n x w := by
      unfold Flip at he
      simp [power,he,Finset.prod_mul_distrib,flipSign]
    have b : (flipSign σ w : ℝ) * (flipSign σ w : ℝ) = 1 := by
      simp only [flipSign,Rat.cast_prod,← Finset.prod_mul_distrib,a,Finset.prod_const_one]
    simp only [pairAvg,Pi.smul_apply,Pi.add_apply,smul_eq_mul,e]
    rw [mul_left_comm, mul_add,← mul_assoc,b,one_mul,add_comm]
  · rw [pairAvg,(row_form _ _).scale,(row_form _ _).plus,hx.row_zero hp,hy.row_zero hp,
      add_zero,mul_zero]

omit [Fintype I] in
theorem power_cons (x : Vec I) (w : Tuple n I) (i : I) :
    power (n+1) x (Fin.cons i w) = x i * power n x w := by
  simp [power,Fin.prod_univ_succ]

omit [Fintype I] in
theorem power_key (x : Vec I) {h : I} (hx : x h = 1) (n : ℕ) :
    power n x (fun _ => h) = 1 := by simp [power,hx]

def Represents (n : ℕ) (h : I) (f : Vec I → ℝ) :=
  ∃ r : Tensor n I → ℝ, Form r ∧ ∀ x : Vec I, x h = 1 → r (power n x) = f x

theorem read (p : QPoly I) (h : I) :
    ∃ b, ∀ n ≥ b, Represents n h (fun x => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,fun n _ => ⟨_,Form.mul a (.get (fun _ => h)),fun x hx =>
      by simp [power_key x hx]⟩⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,fun n hn => ?_⟩
    obtain ⟨r,hr,er⟩ := ha n (by omega)
    obtain ⟨s,hs,es⟩ := hb n (by omega)
    exact ⟨_,hr.add hs,fun x hx => by simp only [er _ hx,es _ hx,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,hr,er⟩ := ha n (by omega)
      let e (w : Tuple n I) : Tuple (n+1) I := Fin.cons i w
      refine ⟨_,hr.restrict e,fun x hx => ?_⟩
      have he : power (n+1) x ∘ e = x i • power n x :=
        funext fun w => power_cons x w i
      simp only [he,hr.scale,er x hx,map_mul,aeval_X,mul_comm]

end SwitchingUES.Tensors
