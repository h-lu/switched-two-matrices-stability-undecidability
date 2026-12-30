module

public import SwitchingUES.Proof.Chart

/-! One involution orbit suffices. In all high grades an invariant moment is detected by its distinguished component. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


def parity (σ : I → ℂ) (w : Fin n → I) := ∏ j, σ (w j)

def Even (σ : I → ℂ) (L : Moment I) :=
  ∀ n (w : Fin n → I), parity σ w * L (word w) = L (word w)

def SingleOrbit (A : Ideal (RingOf I)) (σ : I → ℂ) :=
  ∀ x y, Root A x → Root A y → x = y ∨ x = fun i => σ i * y i

structure SimpleOrbit (A : Ideal (RingOf I)) (h : I) (σ : I → ℂ) : Prop where
  inf : NoInfinity A h
  simple : Simple (affine A h)
  orbit : SingleOrbit (affine A h) σ
  signs : ∀ i, σ i * σ i = 1
  fixed : σ h = 1

def Detects (A : Ideal (RingOf I)) (h : I) (σ : I → ℂ) (n : ℕ) :=
  ∀ L, Grade n L → Kills A L → Even σ L → L (X h ^ n) = 0 → L = 0

structure Good (A : Ideal (RingOf I)) (h : I) (σ : I → ℂ) (n : ℕ) : Prop where
  inj : Injects A h n
  sep : Detects A h σ n

variable {A : Ideal (RingOf I)} {h : I} {L : Moment I} {σ : I → ℂ}

theorem Even.slice (he : Even σ L) (hf : σ h = 1) : Even σ (Tensors.slice L h) := by
  intro k w
  have e := he _ (Fin.cons (α := fun _ => I) h w)
  rw [word_cons,parity,Fin.prod_univ_succ,Fin.cons_zero,hf,one_mul] at e
  simpa [parity,slice_apply] using e

theorem Even.chart (he : Even σ L) (hf : σ h = 1) (n : ℕ) :
    Even σ (Tensors.chart h n L) := by
  induction n generalizing L with
  | zero => exact he
  | succ n ih =>
    intro k w
    rw [chart_succ,mul_add,he,ih (he.slice hf)]

theorem Good.next (e : Good A h σ n) (hf : σ h = 1) : Good A h σ (n+1) := by
  refine ⟨e.inj.next,fun L hg ha he hz => e.inj.next L hg ha ?_⟩
  apply e.sep _ (hg.slice h) (ha.slice h) (he.slice hf)
  rw [slice_apply,← pow_succ']
  exact hz

theorem Good.higher (e : Good A h σ n) (hf : σ h = 1) (hm : n ≤ m) : Good A h σ m := by
  induction hm with
  | refl => exact e
  | step _ ih => exact ih.next hf

private theorem descend (i : Injects A h m) (hm : m ≤ n)
    (hg : Grade n L) (ha : Kills A L)
    (hz : ∀ w : Fin m → I, chart h n L (word w) = 0) : L = 0 := by
  induction hm generalizing L with
  | refl =>
    apply hg.zero
    intro w
    exact (hg.at_grade h w).symm.trans (hz w)
  | @step n hm ih =>
    apply i.higher (Nat.le.step hm) _ hg ha
    apply ih (hg.slice h) (ha.slice h)
    intro w
    have he := hz w
    rw [chart_succ,hg (ne_of_lt (Nat.lt_succ_of_le hm)),zero_add] at he
    exact he

variable [Fintype I]

theorem SimpleOrbit.fixed_value (ho : SimpleOrbit A h σ) (w : Fin m → I) :
    ∃ c : ℂ, word w + parity σ w • word w - C c ∈ affine A h := by
  by_cases he : ∃ x, Root (affine A h) x
  · obtain ⟨x,hx⟩ := he
    let c := eval x (word w) + parity σ w * eval x (word w)
    refine ⟨c,ho.simple.membership _ fun y hy => ?_⟩
    have e (x : I → ℂ) :
        eval x (word w + parity σ w • word w - C c) =
          eval x (word w) + parity σ w * eval x (word w) - c := by
      rw [← C_mul',map_sub,map_add,map_mul,eval_C,eval_C]
    rw [e]
    rcases ho.orbit _ _ hy hx with rfl | he
    · exact sub_self _
    · have hpar : parity σ w * parity σ w = 1 := by
        simp only [parity,← Finset.prod_mul_distrib,ho.signs,Finset.prod_const_one]
      have eq : eval y (word w) = parity σ w * eval x (word w) := by
        rw [he,eval_word,eval_word,Finset.prod_mul_distrib]; rfl
      rw [eq,← mul_assoc,hpar,one_mul,add_comm]
      exact sub_self _
  · exact ⟨0,ho.simple.membership _ fun x hx => (he ⟨x,hx⟩).elim⟩

theorem SimpleOrbit.eventually (ho : SimpleOrbit A h σ) (w : Fin m → I) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Moment I, Grade n L → Kills A L → Even σ L →
      L (X h ^ n) = 0 → chart h n L (word w) = 0 := by
  obtain ⟨c,hc⟩ := ho.fixed_value w
  obtain ⟨k,hk⟩ := chart_eventually hc
  refine ⟨k,fun n hn L hg ha he hz => ?_⟩
  have e := hk _ hn L hg ha
  rw [map_sub,map_add,map_smul,smul_eq_mul,(he.chart ho.fixed n) m w,
    C_eq_smul_one,map_smul,hg.one,hz,smul_zero,sub_zero] at e
  exact (add_self_eq_zero.mp e)

theorem SimpleOrbit.sufficient (ho : SimpleOrbit A h σ) : ∃ n : ℕ, Good A h σ n := by
  classical
  obtain ⟨m,hm⟩ := ho.inf.injects
  choose N hN using fun w : Fin m → I => ho.eventually w
  let k := max m (Finset.univ.sup N)
  have hk : m ≤ k := le_max_left _ _
  refine ⟨k,hm.higher hk,fun L hg ha he hz => descend hm hk hg ha ?_⟩
  exact fun w => hN w _ (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _))
    _ hg ha he hz

end SwitchingUES.Tensors
