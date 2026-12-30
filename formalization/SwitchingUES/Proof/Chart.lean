module

public import SwitchingUES.Proof.Infinity

/-! Dehomogenization on a finite moment. At a fixed polynomial the truncation error vanishes in all high grades. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


variable {L : Moment I} {h : I} {A : Ideal (RingOf I)}

def chart (h : I) : ℕ → Moment I → Moment I
  | 0,L => L
  | n+1,L => L + chart h n (slice L h)

theorem chart_succ (h : I) (L : Moment I) (n : ℕ) (p : RingOf I) :
    chart h (n+1) L p = L p + chart h n (slice L h) p := rfl

theorem chart_kills (h : I) (n : ℕ) (k : Kills A L) : Kills A (chart h n L) := by
  intro p hp
  induction n generalizing L with
  | zero => exact k p hp
  | succ n ih => rw [chart_succ,k _ hp,ih (k.slice _),add_zero]

theorem Grade.big (h : Grade n L) (hm : n < m) (w : Fin m → I) : L (word w) = 0 :=
  h (ne_of_gt hm) _

theorem Grade.too_big (hg : Grade n L) {u : I} (w : Fin m → I) (hm : n < m) :
    chart u n L (word w) = 0 := by
  induction n generalizing L with
  | zero => exact hg.big hm w
  | succ n ih =>
    rw [chart_succ,hg.big hm,ih (hg.slice _) (by omega),add_zero]

theorem Grade.at_grade (hg : Grade n L) (h : I) (w : Fin n → I) :
    chart h n L (word w) = L (word w) := by
  cases n with
  | zero => rfl
  | succ n => rw [chart_succ,Grade.too_big (u := h) (hg.slice h) w (by omega),add_zero]

theorem Grade.shift (hg : Grade n L) (h : I) (p : RingOf I) :
    chart h n L (X h * p) - chart h n L p = -(L p) := by
  induction n generalizing L with
  | zero =>
    have hzero : L (X h * p) = 0 := by
      induction p using word_induct with
      | hw m w => rw [← word_cons]; exact hg.big (by omega) _
      | hs c p hp => rw [mul_smul_comm,map_smul,hp,smul_zero]
      | ha p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
    rw [chart,hzero,zero_sub]
  | succ n ih =>
    rw [chart_succ,chart_succ]
    have he := ih (hg.slice h)
    rw [slice_apply] at he
    linear_combination he

theorem Grade.pad (hg : Grade n L) (h : I) {m} (hm : m ≤ n) (w : Fin m → I) :
    chart h n L (word w) = L ((X h)^(n-m) * word w) := by
  induction n generalizing L with
  | zero =>
    rw [chart, Nat.zero_sub,pow_zero,one_mul]
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | ht
    · rw [hg.at_grade,Nat.sub_self,pow_zero,one_mul]
    rw [chart_succ,hg (ne_of_lt ht),zero_add,ih (hg.slice h) (Nat.le_of_lt_succ ht),
      slice_apply,Nat.succ_sub (Nat.le_of_lt_succ ht),pow_succ',mul_assoc]

theorem Grade.one (hg : Grade n L) (h : I) :
    chart h n L 1 = L ((X h)^n) := by
  simpa only [word_zero,Nat.sub_zero,mul_one] using hg.pad h (Nat.zero_le _) Fin.elim0

theorem grade_eventually (p : RingOf I) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Moment I, Grade n L → L p = 0 := by
  induction p using word_induct with
  | hw m w => exact ⟨m+1, fun n hn _ hg => hg (by omega) _⟩
  | hs c p hp =>
    obtain ⟨k,hk⟩ := hp
    exact ⟨k,fun n hn L hg => by rw [map_smul,hk _ hn _ hg,smul_zero]⟩
  | ha p q hp hq =>
    obtain ⟨k,hk⟩ := hp
    obtain ⟨j,hj⟩ := hq
    exact ⟨max k j,fun n hn L hg => by
      rw [map_add,hk n (le_trans (le_max_left _ _) hn) L hg,
        hj n (le_trans (le_max_right _ _) hn) L hg,add_zero]⟩

def affine (A : Ideal (RingOf I)) (h : I) : Ideal (RingOf I) :=
  A ⊔ Ideal.span {X h - 1}

theorem chart_root {x : I → ℂ} : Root (affine A h) x ↔ Root A x ∧ x h = 1 := by
  constructor
  · intro e
    exact ⟨fun p hp => e p (Ideal.mem_sup_left hp),by
      have he := e (X h-1) (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
      rw [map_sub, eval_X,map_one,sub_eq_zero] at he
      exact he⟩
  · rintro ⟨e,hx⟩ p hp
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
    simp [e _ hu,hx]

theorem chart_eventually {p : RingOf I} (hp : p ∈ affine A h) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Moment I, Grade n L → Kills A L → chart h n L p = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨k,hk⟩ := grade_eventually q
  refine ⟨k,fun n hn L hg ha => ?_⟩
  rw [map_add,chart_kills _ _ ha _ hu,zero_add, sub_mul,one_mul,map_sub,hg.shift,hk _ hn _ hg,neg_zero]

end SwitchingUES.Tensors
