module

public import SwitchingUES.Proof.Simple

/-! Homogeneous moments as linear functionals. Slicing a tensor corresponds to multiplication by one variable. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


abbrev Moment (I : Type) := Module.Dual ℂ (RingOf I)

def word (w : Fin n → I) : RingOf I := ∏ j, X (w j)

theorem word_zero (w : Fin 0 → I) : word w = 1 := by simp [word]

theorem word_succ (w : Fin (n+1) → I) : word w = X (w 0) * word (Fin.tail w) :=
  Fin.prod_univ_succ _

theorem word_cons (i : I) (w : Fin n → I) :
    word (Fin.cons i w) = X i * word w := by
  simp [word, Fin.prod_univ_succ]

theorem const_word (i : I) : word (fun _ : Fin n => i) = X i ^ n := by
  simp [word]

theorem eval_word (x : I → ℂ) (w : Fin n → I) :
    eval x (word w) = ∏ j, x (w j) := by simp [word]

/-- Induction with arbitrary monomials and only scalar-linear closure. -/
theorem word_induct {P : RingOf I → Prop} (hw : ∀ n (w : Fin n → I), P (word w))
    (hs : ∀ c : ℂ, ∀ p, P p → P (c • p))
    (ha : ∀ p q, P p → P q → P (p+q)) (p : RingOf I) : P p := by
  suffices ∀ n (w : Fin n → I), P (p * word w) by
    simpa only [word_zero,mul_one] using this 0 Fin.elim0
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro n w
    rw [C_mul']
    exact hs _ _ (hw _ w)
  | add p q hp hq =>
    intro n w
    rw [add_mul]
    exact ha _ _ (hp _ w) (hq _ w)
  | mul_X p i hp =>
    intro n w
    rw [mul_assoc,← word_cons]
    exact hp _ _

def Grade (n : ℕ) (L : Moment I) : Prop :=
  ∀ {m}, m ≠ n → ∀ w : Fin m → I, L (word w) = 0

def slice (L : Moment I) (i : I) : Moment I :=
  L.comp (LinearMap.mulLeft ℂ (X i))

theorem slice_apply (L : Moment I) (i : I) (p) : slice L i p = L (X i * p) := rfl

theorem slice_comm (L : Moment I) (i j : I) :
    slice (slice L i) j = slice (slice L j) i := by
  apply LinearMap.ext
  intro p
  simp only [slice_apply]
  exact congrArg L (mul_left_comm (X i) (X j) p)

variable {L : Moment I} {A : Ideal (RingOf I)}

theorem Grade.slice (h : Grade (n+1) L) (i : I) : Grade n (Tensors.slice L i) := by
  intro k hk w
  rw [slice_apply,← word_cons]
  exact h (by omega) _

theorem Grade.zero (h : Grade n L) (hz : ∀ w : Fin n → I, L (word w) = 0) : L = 0 := by
  apply LinearMap.ext
  intro p
  change L p = 0
  induction p using word_induct with
  | hw k w =>
    by_cases hk : k = n
    · subst k; exact hz w
    · exact h hk w
  | hs c p hp => rw [map_smul,hp,smul_zero]
  | ha p q hp hq => rw [map_add,hp,hq,add_zero]

theorem Grade.zero_of_slices (h : Grade (n+1) L) (hz : ∀ i, Tensors.slice L i = 0) : L = 0 := by
  apply h.zero
  intro w
  rw [word_succ,← slice_apply,hz]
  rfl

def Kills (A : Ideal (RingOf I)) (L : Moment I) := ∀ p ∈ A, L p = 0

theorem Kills.slice (h : Kills A L) (i : I) : Kills A (Tensors.slice L i) :=
  fun _ hp => h _ (A.mul_mem_left _ hp)

theorem Kills.of_generators {G : Set (RingOf I)} (h : ∀ p ∈ G, ∀ q, L (q*p) = 0) :
    Kills (Ideal.span G) L := by
  intro p hp
  suffices ∀ q, L (q*p) = 0 by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add a b _ _ ha hb => intro q; rw [mul_add,map_add,ha,hb,add_zero]
  | smul a b _ hb => intro q; rw [smul_eq_mul,← mul_assoc,hb]

end SwitchingUES.Tensors
