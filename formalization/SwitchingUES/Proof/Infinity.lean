module

public import SwitchingUES.Proof.Moments

/-! In the absence of roots at infinity the distinguished contraction is injective in all high degrees. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


variable {A : Ideal (RingOf I)} {h : I} {L : Moment I}

def NoInfinity (A : Ideal (RingOf I)) (h : I) :=
  ∀ x, Root A x → x h = 0 → x = 0

def Injects (A : Ideal (RingOf I)) (h : I) (n : ℕ) :=
  ∀ L, Grade n L → Kills A L → slice L h = 0 → L = 0

theorem Injects.next (e : Injects A h n) : Injects A h (n+1) := by
  intro L hg ha hz
  apply hg.zero_of_slices
  intro i
  apply e _ (hg.slice i) (ha.slice i)
  rw [slice_comm,hz]
  rfl

theorem Injects.higher (e : Injects A h n) (hm : n ≤ m) : Injects A h m := by
  induction hm with
  | refl => exact e
  | step _ ih => exact ih.next

theorem Kills.sup (ha : Kills A L) {B : Ideal (RingOf I)} (hb : Kills B L) :
    Kills (A ⊔ B) L := by
  intro p hp
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,ha _ hu,hb _ hv,add_zero]

theorem Kills.coordinate (hz : Tensors.slice L h = 0) : Kills (Ideal.span {X h}) L := by
  intro p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [← slice_apply,hz]
  rfl

variable [Fintype I]

private theorem high_words (B : Ideal (RingOf I))
    (hne : ∀ x, Root B x → x = 0) :
    ∃ n : ℕ, ∀ w : Fin n → I, word w ∈ B := by
  classical
  have powers (i : I) : ∃ k : ℕ, (X i : RingOf I)^k ∈ B := by
    change (X i : RingOf I) ∈ B.radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    have he : Root B x := fun p hp => by simpa [aeval_eq_eval] using hx p hp
    simp [hne _ he]
  choose k hk using powers
  refine ⟨(∑ i, k i)+1,fun w => ?_⟩
  let U := Finset.univ (α := Fin ((∑ i, k i)+1))
  have count : (∑ i, (U.filter (fun j => w j = i)).card) = (∑ i, k i)+1 := by
    simpa [U] using Finset.sum_card_fiberwise_eq_card_filter U Finset.univ w
  have large : ∃ i, k i ≤ (U.filter (fun j => w j = i)).card := by
    by_contra! h
    exact Nat.not_succ_le_self _ (count ▸
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).le)))
  obtain ⟨i,hi⟩ := large
  let T := U.filter (fun j => w j = i)
  have he : (∏ j ∈ T, (X (w j) : RingOf I)) = X i ^ T.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg X (Finset.mem_filter.mp hj).2
  apply B.mem_of_dvd _ (hk i)
  apply dvd_trans (pow_dvd_pow (X i) (show k i ≤ T.card from hi))
  rw [← he]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun j => X (w j)) (Finset.filter_subset _ _)

theorem NoInfinity.injects (h0 : NoInfinity A h) : ∃ n, Injects A h n := by
  let B := A ⊔ Ideal.span {X h}
  have hne (x) (hx : Root B x) : x = 0 := by
    refine h0 x (fun p hp => hx p (Ideal.mem_sup_left hp)) ?_
    simpa using hx (X h) (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  obtain ⟨n,hn⟩ := high_words B hne
  exact ⟨n,fun L hg ha hz => hg.zero (fun w => ha.sup (Kills.coordinate hz) _ (hn w))⟩

end SwitchingUES.Tensors
