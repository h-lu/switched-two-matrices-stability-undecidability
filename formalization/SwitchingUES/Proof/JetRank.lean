module

public import SwitchingUES.Proof.Jets

/-! Successively omit frequencies. A state in the forcing direction has zero jet through order 2n−2. Zero state also kills the last coefficient. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n : ℕ}

namespace Bank

variable (U : Bank n)


variable {f : Jet} {z : ℂ}

theorem not_sq {i j : Fin n} (h : i ≠ j) : (U.w i : ℂ)^2 ≠ (U.w j : ℂ)^2 := by
  have e : U.w i ^ 2 ≠ U.w j ^ 2 :=
    fun b => h (U.inj ((sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp b))
  exact_mod_cast e

theorem one_missing (h : U.state f = z • pin) (i : Fin n) :
    U.tune (Finset.univ.erase i) 0 f = 0 ∧
    U.tune (Finset.univ.erase i) 1 f = z * (U.w i : ℂ)^2 := by
  have e := congrFun h (i,true)
  have d := congrFun h (i,false)
  rw [state_t] at e
  rw [state_f] at d
  simp only [pin,Pi.smul_apply,smul_eq_mul,ite_true,Bool.false_eq_true,
    ite_false,mul_zero,mul_one] at e d
  exact ⟨(div_eq_zero_iff.mp e).resolve_right (U.cw i),
    (div_eq_iff (pow_ne_zero 2 (U.cw i))).mp d⟩

private theorem erase_eq {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) (h : s.card + 1 = n) : s = Finset.univ.erase i :=
  Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨Finset.subset_univ _,hi⟩)
    (by simp; omega)

theorem tune_step {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (k : ℕ) (f : Jet) :
    (U.w i : ℂ)^2 * U.tune (insert i s) k f =
    (U.w i : ℂ)^2 * U.tune s k f + U.tune s (k+2) f := by
  rw [tune_cons U hi, mul_add,mul_div_cancel₀ _ (pow_ne_zero _ (U.cw i))]

private theorem descend (h : U.state f = z • pin) (r : ℕ) (hr : r ≤ 1) (hz : z = 0 ∨ r = 1)
    (s : Finset (Fin n)) : ∀ k, k + 2*s.card + r < 2*n → U.tune s k f = 0 := by
  have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
  refine Finset.strongDownwardInductionOn (n := n) (p := fun s : Finset (Fin n) =>
    ∀ k, k + 2*s.card + r < 2*n → U.tune s k f = 0) s ?_ hs
  · intro s ih u k hk
    by_cases b : s.card+1 = n
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < sᶜ.card by
        rw [Finset.card_compl,Fintype.card_fin]; omega)
      rw [erase_eq (Finset.mem_compl.mp hi) b]
      rcases (show k = 0 ∨ k = 1 ∧ z = 0 by
        by_cases e : k = 0
        · exact .inl e
        exact .inr ⟨by omega,hz.resolve_right (by omega)⟩) with rfl | ⟨rfl,hz⟩
      · exact (U.one_missing h i).1
      rw [(U.one_missing h i).2,hz,zero_mul]
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < sᶜ.card by
      rw [Finset.card_compl,Fintype.card_fin]; omega)
    replace hi := Finset.mem_compl.mp hi
    replace hj := Finset.mem_compl.mp hj
    have ci := Finset.card_insert_of_notMem hi
    have cj := Finset.card_insert_of_notMem hj
    have f₁ := ih (t₂ := insert i s) (by omega) (Finset.ssubset_insert hi)
    have f₂ := ih (t₂ := insert j s) (by omega) (Finset.ssubset_insert hj)
    have ne := sub_ne_zero.mpr (U.not_sq hij)
    by_cases le : k < 2
    · have e : (U.w i : ℂ)^2 * U.tune (insert i s) k f =
          (U.w j : ℂ)^2 * U.tune (insert j s) k f := by
        by_cases few : k + 2*(s.card+1) + r < 2*n
        · rw [f₁ k (by omega),f₂ k (by omega),mul_zero,mul_zero]
        have ki : k = 1 := by omega
        rw [ki,erase_eq (show j ∉ insert i s by simp [hj,hij.symm]) (by omega),
          erase_eq (show i ∉ insert j s by simp [hi,hij]) (by omega),
          (U.one_missing h i).2,(U.one_missing h j).2]
        ring
      rw [tune_step U hi,tune_step U hj] at e
      apply (mul_eq_zero.mp (show ((U.w i : ℂ)^2 - (U.w j : ℂ)^2) * U.tune s k f = 0 from
        by linear_combination e)).resolve_left ne
    obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2,by omega⟩
    have ei := U.tune_step hi l f
    have ej := U.tune_step hj l f
    rw [f₁ _ (by omega),mul_zero] at ei
    rw [f₂ _ (by omega),mul_zero] at ej
    apply (mul_eq_zero.mp (show ((U.w i : ℂ)^2 - (U.w j : ℂ)^2) * U.tune s (l+2) f = 0 from
      by linear_combination (U.w j : ℂ)^2 * ei - (U.w i : ℂ)^2 * ej)).resolve_left ne

theorem state_rank (h : U.state f = z • pin) : flat (2*n-1) f := by
  intro k hk
  simpa using U.descend h 1 le_rfl (.inr rfl) ∅ k (by simp; omega)

theorem state_zero (h : U.state f = 0) : flat (2*n) f := by
  intro k hk
  have e : U.state f = (0 : ℂ) • pin := by rw [h,zero_smul]
  simpa using U.descend e 0 (by decide) (.inl rfl) ∅ k (by simpa)

end Bank
end SwitchingUES.Waves
