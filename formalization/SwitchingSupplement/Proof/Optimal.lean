module

public import SwitchingSupplement.Proof.Exchange
public import SwitchingSupplement.Proof.Single

/-! Supporting scalar endpoints and the first variation at an arbitrary positive time. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open Real (exp)
open Matrix

variable {m n : ℕ} {V : Family m n} {A B : ℝ → Mat n ℝ}
    {p : ℝ → State n} {q x : State n} {T t u c : ℝ}

def Supports (V : Family m n) (q x : State n) (c : ℝ) : Prop :=
  ∀ B, Hull V B → ∀ u, 0 ≤ u → q ⬝ᵥ (flow B u *ᵥ x) ≤ exp (c*u)

def optimal (A : ℝ → Mat n ℝ) (q x : State n) (c T : ℝ) : Prop :=
  q ⬝ᵥ (flow A T *ᵥ x) = exp (c*T)

theorem d_dot {f : ℝ → State n} {y : State n} (q : State n) (d : HasDerivAt f y t) :
    HasDerivAt (fun u => q ⬝ᵥ f u) (q ⬝ᵥ y) t :=
  HasDerivAt.fun_sum (A := fun i u => q i * f u i)
    fun i _ => (index_derivative d i).const_mul _

theorem right_deriv_le {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a 0)
    (h : ∀ t, 0 ≤ t → f t ≤ f 0) : a ≤ 0 := by
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [zero_add,smul_eq_mul]
  have p : 0 < u := hu
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr p.le) (sub_nonpos.mpr (h u p.le))

variable [NeZero n]

theorem adjoint_final (hA : Hull V A) (q : State n) (hT : 0 ≤ T) :
    ∃ p, Solves (adjointLaw A) p ∧ p T = q := by
  refine ⟨_,(hull_cap hA).adjoint.solves ((flow A T)ᵀ *ᵥ q),?_⟩
  have e := congrArg Matrix.transpose (mul_eq_one_comm.mp ((hull_cap hA).reverse hT))
  rw [transpose_mul,transpose_transpose,transpose_one] at e
  rw [mulVec_mulVec,e,one_mulVec]

theorem adjoint_suffix (hA : Hull V A) (hp : Solves (adjointLaw A) p) (hq : p T = q)
    (ht : 0 ≤ t) (he : t ≤ T) :
    p t = (flow (shift A t) (T-t))ᵀ *ᵥ q := by
  have hu : 0 ≤ T-t := sub_nonneg.mpr he
  have eq := (hull_cap hA).adjoint.cocycle ht hu
  rw [add_sub_cancel] at eq
  have h := (hull_cap hA).adjoint.transition.2.2 p hp
  rw [← hq,h T (ht.trans he),eq,← mulVec_mulVec,← h t ht,mulVec_mulVec]
  have e := congrArg Matrix.transpose ((hull_cap (shift_hull hA ht)).reverse hu)
  rw [transpose_mul,transpose_transpose,transpose_one] at e
  change _ = ((flow (shift A t) (T-t))ᵀ * flow (adjointLaw (shift A t)) (T-t)) *ᵥ _
  rw [e,one_mulVec]

theorem suffix_pairing (hA : Hull V A) (hp : Solves (adjointLaw A) p) (hq : p T = q)
    (ht : 0 ≤ t) (he : t ≤ T) (x : State n) :
    p t ⬝ᵥ (flow A t *ᵥ x) = q ⬝ᵥ (flow A T *ᵥ x) := by
  have e := (hull_cap hA).cocycle ht (sub_nonneg.mpr he)
  rw [add_sub_cancel] at e
  rw [adjoint_suffix hA hp hq ht he,mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,← e]

theorem tail_objective (h : Supports V q x c) (hA : Hull V A)
    (hp : Solves (adjointLaw A) p) (hq : p T = q)
    (ht : 0 ≤ t) (he : t ≤ T) (hB : Hull V B) (hu : 0 ≤ u) :
    p t ⬝ᵥ (flow B u *ᵥ x) ≤ exp (c*((T-t)+u)) := by
  rw [adjoint_suffix hA hp hq ht he,mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec]
  have hs := shift_hull hA ht
  have htu := sub_nonneg.mpr he
  have f := h _ (splice_hull hB hs u) _ (add_nonneg hu htu)
  rwa [splice_flow hB hs hu htu,add_comm u] at f

theorem running_eq (h : Supports V q x c) (hA : Hull V A)
    (hp : Solves (adjointLaw A) p) (hq : p T = q) (ho : optimal A q x c T)
    (ht : 0 < t) (he : t ≤ T)
    (hd : HasDerivAt (flow A) (A t * flow A t) t) :
    p t ⬝ᵥ (A t *ᵥ (flow A t *ᵥ x)) = exp (c*T)*c := by
  let f := fun u => p t ⬝ᵥ (flow A u *ᵥ x) - exp (c*((T-t)+u))
  have e : f t = 0 := by
    unfold f
    rw [suffix_pairing hA hp hq ht.le he,show q ⬝ᵥ _ = _ from ho,sub_add_cancel,sub_self]
  have hm : IsLocalMax f t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [e]
    exact sub_nonpos.mpr (tail_objective h hA hp hq ht.le he hA hu.le)
  have df := (d_dot (p t) (mv_derivative x hd)).fun_sub
    ((((hasDerivAt_id' t).const_add (T-t)).const_mul c).exp)
  have eq := hm.hasDerivAt_eq_zero df
  rw [sub_add_cancel,mul_one] at eq
  rw [mulVec_mulVec]
  exact sub_eq_zero.mp eq

theorem insertion_le (h : Supports V q x c) (hA : Hull V A)
    (hp : Solves (adjointLaw A) p) (hq : p T = q) (ho : optimal A q x c T)
    (ht : 0 ≤ t) (he : t ≤ T) (M : Mat n ℝ) (hM : M ∈ convexHull ℝ (range V)) :
    p t ⬝ᵥ (M *ᵥ (flow A t *ᵥ x)) ≤ exp (c*T)*c := by
  let y := flow A t *ᵥ x
  let f := fun u => p t ⬝ᵥ (Single.expAt M u *ᵥ y) - exp (c*(T+u))
  have ez : f 0 = 0 := by
    unfold f y
    rw [Single.expAt_zero,one_mulVec,add_zero,suffix_pairing hA hp hq ht he]
    exact sub_eq_zero.mpr ho
  have hb : Hull V (fun _ => M) := ⟨aemeasurable_const,Eventually.of_forall fun _ => hM⟩
  have hm (u : ℝ) (hu : 0 ≤ u) : f u ≤ f 0 := by
    rw [ez]
    apply sub_nonpos.mpr
    have e := tail_objective h hA hp hq ht he (splice_hull hA hb t) (add_nonneg ht hu)
    rwa [splice_flow hA hb ht hu,Single.constant_flow M hu,← mulVec_mulVec,
      ← add_assoc,sub_add_cancel] at e
  have df := (d_dot (p t) (mv_derivative y (Single.d_expAt M 0))).fun_sub
    ((((hasDerivAt_id' (0:ℝ)).const_add T).const_mul c).exp)
  have eq := right_deriv_le df hm
  rw [add_zero,mul_one,Single.expAt_zero,mul_one] at eq
  exact sub_nonpos.mp eq

end SwitchingUES.Supplement.Rank
