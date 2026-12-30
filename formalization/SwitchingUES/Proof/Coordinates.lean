module

public import SwitchingUES.Proof.Evolve

/-! The moment read by a symmetric real tensor. One representative per exponent vector suffices. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils
open scoped Classical

abbrev Tuple (n : ℕ) (I : Type) := Fin n → I
abbrev Tensor (n : ℕ) (I : Type) := Tuple n I → ℝ

def index (w : Tuple n I) : I →₀ ℕ := ∑ j, Finsupp.single (w j) 1

theorem mono_word (w : Tuple n I) : word w = monomial (index w) 1 := by
  induction n with
  | zero => simp [word,index]
  | succ n ih =>
    have he : index w = Finsupp.single (w 0) 1 + index (Fin.tail w) :=
      Fin.sum_univ_succ _
    rw [word_succ,ih,he, X,monomial_mul_monomial,one_mul]

theorem index_length {w : Tuple n I} {v : Tuple m I} (h : index w = index v) : n = m := by
  have h' : word w = word v := by rw [mono_word,mono_word,h]
  have e := congrArg (eval (fun _ : I => (2:ℂ))) h'
  simp only [eval_word,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
  apply pow_right_injective₀ (a := (2:ℕ)) (by decide) (by decide)
  exact_mod_cast e

def Symm (T : Tensor n I) := ∀ w v, index w = index v → T w = T v

def power (n : ℕ) (x : Vec I) : Tensor n I := fun w => ∏ j, x (w j)

theorem symm_power (n : ℕ) (x : Vec I) : Symm (power n x) := by
  intro w v e
  have he : word w = word v := by rw [mono_word,mono_word,e]
  have eq := congrArg (eval (fun i => (x i : ℂ))) he
  simpa [eval_word,power,← Complex.ofReal_prod] using eq

variable [Fintype I]

def indices (n : ℕ) (I : Type) [Fintype I] : Finset (I →₀ ℕ) :=
  Finset.univ.image (index (n := n))

theorem rep_exists (e : ↥(indices n I)) : ∃ w : Tuple n I, index w = e.val := by
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp e.property
  exact ⟨w,hw⟩

def rep (e : ↥(indices n I)) : Tuple n I := (rep_exists e).choose

theorem index_rep (e : ↥(indices n I)) : index (rep e) = e.val := (rep_exists e).choose_spec

def moment (T : Tensor n I) : Moment I :=
  ∑ e : ↥(indices n I), (T (rep e) : ℂ) • lcoeff ℂ e.val

theorem moment_eval (T : Tensor n I) (p : RingOf I) :
    moment T p = ∑ e : ↥(indices n I), (T (rep e) : ℂ) * p.coeff e.val := by
  simp [moment,LinearMap.sum_apply,lcoeff_apply]

theorem moment_grade (T : Tensor n I) : Grade n (moment T) := by
  intro m hm w
  rw [moment_eval, mono_word]
  apply Finset.sum_eq_zero
  intro e _
  have h : index w ≠ e.val :=
    fun he => hm (index_length (he.trans (index_rep e).symm))
  rw [coeff_monomial,ite_eq_right h,mul_zero]

theorem Symm.read {T : Tensor n I} (ht : Symm T) (w : Tuple n I) :
    moment T (word w) = (T w : ℂ) := by
  let e : ↥(indices n I) := ⟨index w,Finset.mem_image_of_mem index (Finset.mem_univ _)⟩
  rw [moment_eval,mono_word,Finset.sum_eq_single e]
  · have he : index w = e.val := rfl
    rw [coeff_monomial,ite_eq_left he,mul_one,ht (rep e) w ((index_rep e).trans he.symm)]
  · intro a _ ha
    have hn : index w ≠ a.val := fun h => ha (Subtype.ext h.symm)
    rw [coeff_monomial,ite_eq_right hn,mul_zero]
  · simp

theorem Symm.detect {T : Tensor n I} (ht : Symm T) (he : moment T = 0) : T = 0 := by
  funext w
  have e := ht.read w
  rw [he,LinearMap.zero_apply] at e
  exact Complex.ofReal_eq_zero.mp e.symm

def ofRat : MvPolynomial I ℚ →+* RingOf I :=
  MvPolynomial.map (algebraMap ℚ ℂ)

def row (n : ℕ) (p : MvPolynomial I ℚ) (T : Tensor n I) :=
  ∑ e : ↥(indices n I), (p.coeff e.val : ℝ) * T (rep e)

theorem row_form (p : MvPolynomial I ℚ) (n : ℕ) : Form (row n p) :=
  Form.sum _ (fun _ _ => Form.mul _ (Form.get _))

theorem row_eq (T : Tensor n I) (p : MvPolynomial I ℚ) :
    (row n p T : ℂ) = moment T (ofRat p) := by
  rw [row,moment_eval]
  push_cast
  exact Finset.sum_congr rfl fun e _ => by simp [ofRat,coeff_map,mul_comm]

end SwitchingUES.Tensors
