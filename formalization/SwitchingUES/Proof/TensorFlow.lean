module

public import SwitchingUES.Proof.Transport

/-! The sum of the generators acting on individual slots is an actual rational skew pencil. Differentiation of tensor products holds for a.e. input. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils Function Filter MeasureTheory

variable {A : FieldOp I} {v : Law}

private theorem aff_sum {J : Type} [Fintype I] (s : Finset J)
    (f : J → ℝ → Vec I → ℝ) (hf : ∀ j, Aff (f j)) :
    Aff (fun r x => ∑ j ∈ s, f j r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

def tensor (A : FieldOp I) (n : ℕ) : FieldOp (Tuple n I) := fun r T w =>
  ∑ i, A r (fun j => T (update w i j)) (w i)

variable [Fintype I]

theorem tensor_aff (ha : Pencil A) (n : ℕ) : Pencil (tensor A n) := fun w =>
  aff_sum _ _ fun i => (ha (w i)).restrict (fun j => update w i j)

private def swapSlot (i : Fin n) : Equiv.Perm (Tuple n I × I) :=
  Involutive.toPerm (fun w => (update w.1 i w.2,w.1 i)) (by
    rintro ⟨w,a⟩; simp [update_idem])

theorem tensor_skew [Nonempty I] (ha : ∀ v x, (∑ i, x i * A v x i) = 0)
    (r : ℝ) (T : Tensor n I) :
    (∑ w, T w * tensor A n r T w) = 0 := by
  simp only [tensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let f (w : Tuple n I × I) := T w.1 * A r (fun j => T (update w.1 i j)) (w.1 i)
  have he := Equiv.sum_comp (swapSlot i) f
  have hs : (∑ p, f (swapSlot i p)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun w _ => ?_
    have e (j : I) : swapSlot i (w,j) = (update w i j,w i) := rfl
    simpa only [f,e,update_self,update_idem] using
      ha r (fun j => T (update w i j))
  rw [he, Fintype.sum_prod_type] at hs
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by positivity)

def multi (x : Fin n → Vec I) : Tensor n I := fun w => ∏ i, x i (w i)

omit [Fintype I] in
private theorem multi_slot (x : Fin n → Vec I) (w : Tuple n I) (i : Fin n) :
    (fun j => multi x (update w i j)) =
    (∏ k ∈ Finset.univ.erase i, x k (w k)) • x i := by
  funext j
  rw [multi,← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  simp only [Pi.smul_apply,smul_eq_mul]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.mem_erase.mp hk).1]

private theorem ac_prod {J : Type} (s : Finset J) (f : J → Law) (hf : ∀ i, AC (f i)) :
    AC (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fun _ _ => const_ac _ _ _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hf _).mul ih

theorem multi_motion (ha : Pencil A) (x : Fin n → ℝ → Vec I)
    (hx : ∀ i, Motion A v (x i)) :
    Motion (tensor A n) v (fun t => multi (fun i => x i t)) := by
  refine ⟨fun w => ac_prod _ (fun i t => x i t (w i)) (fun _ => (hx _).ac _),?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (hx i).der)] with t ht
  intro w
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => x i t (w i)) (f' := fun i => A (v t) (x i t) (w i)) (fun i _ => ht i (w i))
  convert h using 1
  · rfl
  unfold tensor
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multi_slot]
  exact (ha _).scale _ _ _

theorem power_motion (ha : Pencil A) (n : ℕ) {x : ℝ → Vec I} (hx : Motion A v x) :
    Motion (tensor A n) v (fun t => power n (x t)) :=
  multi_motion ha (fun _ => x) (fun _ => hx)

end SwitchingUES.Tensors
