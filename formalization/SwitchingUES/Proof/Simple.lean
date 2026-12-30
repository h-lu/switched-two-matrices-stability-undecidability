module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-! An affine system with no nonzero first variations is reduced. Cotangent separation and Nakayama's lemma give the local calculation at each maximal ideal. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


abbrev RingOf (I : Type) := MvPolynomial I ℂ

def Root (A : Ideal (RingOf I)) (x : I → ℂ) :=
  ∀ p ∈ A, eval x p = 0

/-- The product rule is the only differential structure needed in the ideal calculation. -/
structure Tangent (x : I → ℂ) (δ : RingOf I → ℂ) : Prop where
  const : ∀ a, δ (C a) = 0
  add : ∀ p q, δ (p+q) = δ p + δ q
  mul : ∀ p q, δ (p*q) = eval x p * δ q + eval x q * δ p

def Simple (A : Ideal (RingOf I)) :=
  ∀ x, Root A x → ∀ δ, Tangent x δ → (∀ p ∈ A, δ p = 0) → ∀ i, δ (X i) = 0

theorem Tangent.zero {x : I → ℂ} {δ : RingOf I → ℂ}
    (h : Tangent x δ) (hz : ∀ i, δ (X i) = 0) (p) : δ p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact h.const a
  | add p q hp hq => rw [h.add,hp,hq,add_zero]
  | mul_X p i hp => rw [h.mul,hp,hz,mul_zero,mul_zero,add_zero]

def atPoint (x : I → ℂ) : Ideal (RingOf I) := vanishingIdeal ℂ {x}

theorem mem_atPoint {x : I → ℂ} {p : RingOf I} : p ∈ atPoint x ↔ eval x p = 0 := by
  rw [atPoint,mem_vanishingIdeal_singleton_iff,aeval_eq_eval]

theorem cotangent {A : Ideal (RingOf I)} {x : I → ℂ} (h : Simple A) (hx : Root A x) :
    atPoint x ≤ A ⊔ (atPoint x) • (atPoint x) := by
  let N := A ⊔ (atPoint x) • (atPoint x)
  intro p hp
  change p ∈ Submodule.restrictScalars ℂ N
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  have ann : ∀ q ∈ N, L q = 0 := (Submodule.mem_dualAnnihilator _).mp hL
  let δ (q : RingOf I) := L (q - C (eval x q))
  have e (q : RingOf I) : q - C (eval x q) ∈ atPoint x := by
    rw [mem_atPoint]; simp
  have hd : Tangent x δ := by
    constructor
    · intro a
      simp [δ]
    · intro f g
      unfold δ
      rw [map_add,map_add,← map_add L]
      congr 1
      abel
    · intro f g
      have he : (f - C (eval x f)) * (g - C (eval x g)) ∈ N :=
        Ideal.mem_sup_right (Submodule.smul_mem_smul (e f) (e g))
      have heq : f*g - C (eval x (f*g)) =
          (f - C (eval x f)) * (g - C (eval x g)) +
          C (eval x f) * (g - C (eval x g)) + C (eval x g) * (f - C (eval x f)) := by
        rw [map_mul,map_mul]
        ring
      unfold δ
      rw [heq,map_add,map_add,ann _ he,zero_add,C_mul',C_mul',map_smul,map_smul,
        smul_eq_mul,smul_eq_mul]
  have hz : ∀ q ∈ A, δ q = 0 := by
    intro q hq
    simp only [δ,hx _ hq,map_zero,sub_zero]
    exact ann _ (Ideal.mem_sup_left hq)
  have hf := hd.zero (h x hx δ hd hz) p
  simpa [δ,mem_atPoint.mp hp] using hf

def divide (A : Ideal (RingOf I)) (p : RingOf I) : Ideal (RingOf I) where
  carrier := {q | q * p ∈ A}
  zero_mem' := by change 0 * p ∈ A; simp
  add_mem' := by
    intro a b ha hb
    change (a+b)*p ∈ A
    rw [add_mul]
    exact Ideal.add_mem _ ha hb
  smul_mem' := by
    intro r a ha
    change (r*a)*p ∈ A
    rw [mul_assoc]
    exact A.mul_mem_left r ha

open scoped Pointwise

theorem Simple.membership [Finite I] {A : Ideal (RingOf I)} (h : Simple A)
    (p : RingOf I) (hv : ∀ x, Root A x → eval x p = 0) : p ∈ A := by
  by_contra hn
  have htop : divide A p ≠ ⊤ := by
    intro e
    have he : 1 ∈ divide A p := e.symm ▸ Submodule.mem_top
    exact hn (by simpa using (show 1 * p ∈ A from he))
  obtain ⟨M,hm,hle⟩ := Ideal.exists_le_maximal _ htop
  obtain ⟨x,he⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
  change M = atPoint x at he
  subst M
  have hx : Root A x := fun q hq => mem_atPoint.mp (hle (show q ∈ divide A p from
    Ideal.mul_mem_right _ _ hq))
  obtain ⟨r,hr,hs⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian (atPoint x)) le_rfl (cotangent h hx)
  have hrp : r * p ∈ A :=
    hs (Submodule.smul_mem_pointwise_smul _ _ _ (mem_atPoint.mpr (hv x hx)))
  have hr' := mem_atPoint.mp (hle (show r ∈ divide A p from hrp))
  have hzero := mem_atPoint.mp hr
  simp [hr'] at hzero

end SwitchingUES.Tensors
