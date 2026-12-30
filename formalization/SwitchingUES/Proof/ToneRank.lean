module

public import SwitchingUES.Proof.Variation

/-! A finite family of distinct Fourier modes is independent in the first jets. This includes the two one-sided lists on the complex boundary. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


variable {J : Type} {n : ℕ} {d : J → ℤ}

theorem tone_rank (hd : Function.Injective d) (s : Finset J) (x : J → ℂ)
    (h : ∀ m < s.card, ∑ j ∈ s, x j * freq (d j) ^ m = 0) :
    ∀ j ∈ s, x j = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    have b (m) (hm : m ≤ s.card) :
        x i * freq (d i)^m + ∑ j ∈ s, x j * freq (d j)^m = 0 := by
      simpa only [Finset.sum_insert hi] using h m (by rw [Finset.card_insert_of_notMem hi]; omega)
    have he := ih (fun j => x j * (freq (d j) - freq (d i))) (by
      intro m hm
      have e := b (m+1) hm
      have a : (∑ j ∈ s, x j * (freq (d j) - freq (d i)) * freq (d j)^m) =
          (∑ j ∈ s, x j * freq (d j)^(m+1)) -
            freq (d i) * ∑ j ∈ s, x j * freq (d j)^m := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [a]
      linear_combination e - freq (d i) * b m hm.le)
    have hs (j) (hj : j ∈ s) : x j = 0 := by
      apply (mul_eq_zero.mp (he j hj)).resolve_right
      intro e
      have a := mul_right_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp e)
      have u := hd (show d j = d i by exact_mod_cast (show (d j:ℂ) = (d i:ℂ) from a))
      exact hi (u ▸ hj)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|a
    · have e := b 0 (Nat.zero_le _)
      simpa [Finset.sum_eq_zero hs] using e
    exact hs _ a

theorem Bank.tones [Fintype J] (U : Bank n) (hd : Function.Injective d)
    (hc : Fintype.card J ≤ 2*n-1) (x : J → ℂ) (a : ℂ)
    (h : (∑ j, x j • U.state (tone (d j))) = a • pin) : x = 0 := by
  have e := U.state_rank (f := ∑ j, x j • tone (d j)) (z := a)
    (by simpa only [map_sum,map_smul])
  have b := tone_rank hd Finset.univ x (fun m hm => by
    rw [Finset.card_univ] at hm
    simpa [Finset.sum_apply,tone] using e m (hm.trans_le hc))
  exact funext fun i => b _ (Finset.mem_univ _)

theorem ev_mono_ne (t : ℝ) (j : ℤ) {c : ℂ} (hc : c ≠ 0) :
    ev t (mono j c) ≠ 0 :=
  (ev_mono t j c).trans_ne (mul_ne_zero hc (Complex.exp_ne_zero _))

theorem axis_independent [Fintype J] (U : Bank n) (hd : Function.Injective d)
    (hc : Fintype.card J ≤ 2*n-1)
    (F : J → Series) (he : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ F j = mono (d j) c)
    (t : ℝ) (x : J → ℂ) (a : ℂ)
    (h : (∑ j, x j • U.state (jets t (F j))) = a • pin) : x = 0 := by
  choose c hn e using he
  have hz := U.tones hd hc (fun j => x j * ev t (mono (d j) (c j))) a
    (by simpa only [e,jets_mono,map_smul,mul_smul] using h)
  funext j
  exact (mul_eq_zero.mp (congrFun hz j)).resolve_right (ev_mono_ne _ _ (hn j))

end SwitchingUES.Waves
