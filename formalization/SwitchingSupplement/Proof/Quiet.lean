module

public import SwitchingSupplement.Proof.Single
public import SwitchingUES.Proof.Energy

/-! Differentiating on a level set and propagating linear constraints to constant flows. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Strict


variable {n : ℕ}

theorem deriv_mem (Z : Submodule ℝ (State n)) (x : ℝ → State n) :
    ∀ᵐ t ∂time, x t ∈ Z → ∀ v, HasDerivAt x v t → v ∈ Z := by
  let : NullSingletonClass time := by unfold time; infer_instance
  let S := {t | x t ∈ Z}
  filter_upwards [(countable_setOfPred_isolated_right_within (s := S)).ae_notMem time]
    with t ht
  intro hx v hv
  have : (𝓝[S ∩ Ioi t] t).NeBot := ⟨fun h => ht ⟨hx,h⟩⟩
  have hm : 𝓝[S ∩ Ioi t] t ≤ 𝓝[≠] t :=
    nhdsWithin_mono _ (fun u hu => show u ≠ t from hu.2.ne')
  refine Z.isClosed_of_finiteDimensional.mem_of_tendsto (hv.tendsto_slope.mono_left hm) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_module]
  exact Z.smul_mem _ (Z.sub_mem hs.1 hx)

theorem exp_mem (Z : Submodule ℝ (State n)) {M : Mat n ℝ} {x : State n}
    (h : ∀ k : ℕ, (M^k).mulVec x ∈ Z) (t : ℝ) : (Single.expAt M t).mulVec x ∈ Z := by
  let f : Mat n ℝ →L[ℝ] State n := LinearMap.toContinuousLinearMap
    { toFun := fun A => A.mulVec x
      map_add' := fun A B => Matrix.add_mulVec A B x
      map_smul' := fun a A => Matrix.smul_mulVec a A x }
  change f (NormedSpace.exp (t • M)) ∈ Z
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine Z.isClosed_of_finiteDimensional.mem_of_tendsto
    (f.continuous.continuousAt.tendsto.comp (NormedSpace.expSeries_summable' _).hasSum) ?_
  apply Eventually.of_forall
  intro s
  simp only [Function.comp_apply,map_sum]
  apply Z.sum_mem
  intro k _
  rw [smul_pow,map_smul,map_smul]
  exact Z.smul_mem _ (Z.smul_mem _ (h k))

theorem powers (Z : Submodule ℝ (State n)) {x : ℝ → State n} {B : ℝ → Mat n ℝ}
    (h : Solves B x) (M : Mat n ℝ) :
    ∀ᵐ t ∂time, B t = M → x t ∈ Z → ∀ k : ℕ, (M^k).mulVec (x t) ∈ Z := by
  filter_upwards [h.2,ae_all_iff.mpr
    (fun k : ℕ => deriv_mem Z (fun t => (M^k).mulVec (x t)))] with t ht hv
  intro he hx k
  rw [he] at ht
  induction k with
  | zero => simpa
  | succ k ih =>
    apply hv k ih
    rw [pow_succ,← Matrix.mulVec_mulVec]
    exact (Matrix.toLin' (M^k)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht

variable {m : ℕ} {g : Quad n} {A : Family m n} {loss : State n → ℝ}

theorem zero_space (h : g.Dissipates A loss) (i : Fin m) :
    ∃ Z : Submodule ℝ (State n), ∀ x, x ∈ Z ↔ loss x = 0 := by
  have para (x y : State n) : loss (x + y) + loss (x-y) = 2 * loss x + 2 * loss y := by
    have l : ∀ v, loss v = -g.dot v ((A i).mulVec v) := fun v => by rw [h.identity,neg_neg]
    simp only [l,Matrix.mulVec_add,Matrix.mulVec_sub,Quad.dot,Pi.add_apply,Pi.sub_apply,
      ← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨{ carrier := {x | loss x = 0}
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · intro x y hx hy
    change loss x = 0 at hx
    change loss y = 0 at hy
    change loss (x+y) = 0
    linarith [h.nn (x+y),h.nn (x-y),para x y]
  · have a := h.identity i 0
    simp [Quad.dot] at a
    exact a
  intro c x hx
  change loss x = 0 at hx
  change loss (c • x) = 0
  rw [← neg_eq_zero,← h.identity,Matrix.mulVec_smul]
  have e : g.dot (c • x) (c • (A i).mulVec x) = c^2 * g.dot x ((A i).mulVec x) := by
    simp only [Quad.dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e,h.identity,hx,neg_zero,mul_zero]

end SwitchingUES.Supplement.Strict
