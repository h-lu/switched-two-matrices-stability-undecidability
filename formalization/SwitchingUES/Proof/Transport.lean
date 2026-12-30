module

public import SwitchingUES.Proof.TensorRows

/-! Tensor transitions and the polynomial pairing under an invertible change of coordinates. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils
open scoped Classical

variable [Fintype I] {T U : Tensor n I}

def expand (A : Matrix I I ℝ) (T : Tensor n I) (w : Tuple n I) : ℝ :=
  ∑ z : Tuple n I, (∏ i, A (w i) (z i)) * T z

theorem moment_word (A : Matrix I I ℝ) (T : Tensor n I) (w : Tuple m I) :
    moment T (change A (word w)) =
      ∑ z : Tuple m I, (∏ i, (A (w i) (z i) : ℂ)) * moment T (word z) := by
  have e : change A (word w) =
      ∑ z : Tuple m I, C (∏ i, (A (w i) (z i) : ℂ)) * word z := by
    simp only [word,map_prod,change_X]
    rw [Fintype.prod_sum (κ := fun _ => I)]
    exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [C_mul',map_smul,smul_eq_mul]

theorem transport (A : Matrix I I ℝ) (T : Tensor n I) (ht : Symm T)
    (hx : Symm (expand A T)) (p : RingOf I) :
    moment T (change A p) = moment (expand A T) p := by
  induction p using word_induct with
  | hw k w =>
    rw [moment_word]
    by_cases hk : k = n
    · subst k
      simp only [ht.read,hx.read,expand,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
    · simp only [moment_grade _ hk,mul_zero,Finset.sum_const_zero]
  | hs c p hp => rw [map_smul,map_smul,map_smul,hp]
  | ha p q hp hq => rw [map_add,map_add,map_add,hp,hq]

theorem invert_change [DecidableEq I] {A B : Matrix I I ℝ} (h : B * A = 1)
    (p : RingOf I) : change A (change B p) = p := by
  have e (i : I) : change A (change B (X i)) = X i := by
    simp only [change_X,map_sum,map_mul,change_C,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k, C ((B * A) i k : ℂ) * X k := by
        apply Finset.sum_congr rfl
        intro k _
        simp [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
      _ = _ := by simp [h,Matrix.one_apply, apply_ite, ite_mul]
  have he : (change A).comp (change B) = AlgHom.id ℂ (RingOf I) :=
    MvPolynomial.algHom_ext e
  exact DFunLike.congr_fun he p

theorem kills_pulled [DecidableEq I] (G : Set (QPoly I)) (σ : I → ℚ)
    {P : MotionMatrix I} (ht : Symm T)
    (hi : ∀ t : ℝ, 0 ≤ t → ∃ B, B * P t = 1)
    (hz : ∀ t : ℝ, 0 ≤ t → Constraints G σ (expand (P t) T)) :
    Kills (pulled (complexRows G) P) (moment T) := by
  apply Kills.of_generators
  rintro _ ⟨t,ht₀,p,hp,rfl⟩ q
  obtain ⟨B,hb⟩ := hi _ ht₀
  have hc := hz t ht₀
  have hq : change (P t) (change B q * p) = q * change (P t) p := by
    rw [map_mul,invert_change hb]
  rw [← hq,transport _ T ht hc.1]
  exact hc.kills _ (Ideal.mul_mem_left _ _ (Ideal.subset_span hp))

end SwitchingUES.Tensors
