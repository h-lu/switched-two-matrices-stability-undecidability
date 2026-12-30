module

public import SwitchingSupplement.Proof.Semigroup
public import SwitchingUES.Proof.LongMotions

/-! Compactness of projected, normalized extremal endpoints without irreducibility. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open ImpulsiveProof

variable {m l n : ℕ} [NeZero l] [NeZero n] {V : Family l n} {A : Family m n}
    {F : Flag V} {i : Fin F.r} {x : Space n} {M Y : Endom n} {T K η : ℝ}

/-- The unit ball of the orbit supremum seminorm on the next invariant space. -/
def Ball (F : Flag V) (i : Fin F.r) (x : Space n) : Prop :=
  x ∈ F.V (i.val+1) ∧ ∀ Y ∈ semigroup V, ‖F.compProj i (Y x)‖ ≤ 1

theorem same_projection (F : Flag V) (i : Fin F.r) (hM : M ∈ semigroup V) (x : Space n) :
    F.compProj i (M x) = F.compProj i (M (F.compProj i x)) := by
  have he := F.compProj_ker i (F.invariant _ i.isLt.le M (in_algebra hM) _
    (F.compProj_diff i (x := x)))
  rwa [map_sub,map_sub,sub_eq_zero] at he

theorem Ball.project (h : Ball F i x) : Ball F i (F.compProj i x) ∧ ‖F.compProj i x‖ ≤ 1 := by
  have hx := (F.strict _ i.isLt).le (F.compProj_diff i (x := x))
  have hu := (F.V (i.val+1)).sub_mem h.1 hx
  rw [sub_sub_cancel] at hu
  refine ⟨⟨hu,fun Y hY => ?_⟩,h.2 1 (semigroup V).one_mem⟩
  rw [← same_projection F i hY x]
  exact h.2 Y hY

def sample (F : Flag V) (i : Fin F.r) (Y : Endom n) : Endom n :=
  (F.compProj i).comp (Y.comp (F.V (i.val+1)).starProjection)

theorem sample_bound (hK : Bound F K) (i : Fin F.r) (hY : Y ∈ semigroup V) :
    ‖sample F i Y‖ ≤ K := by
  have hk : 0 ≤ K := zero_le_one.trans hK.1
  apply ContinuousLinearMap.opNorm_le_bound _ hk
  intro z
  exact (hK.2 i Y hY _ ((F.V (i.val+1)).starProjection_apply_mem z)).trans
    (mul_le_mul_of_nonneg_left ((F.V (i.val+1)).norm_starProjection_apply_le z) hk)

theorem sample_apply (i : Fin F.r) (Y : Endom n) (hx : x ∈ F.V (i.val+1))
    (hM : M ∈ semigroup V) :
    sample F i Y (M x) = F.compProj i ((Y*M) x) := by
  have h := F.invariant _ i.isLt M (in_algebra hM) _ hx
  change F.compProj i (Y ((F.V (i.val+1)).starProjection (M x))) = _
  rw [Submodule.starProjection_eq_self_iff.mpr h]
  rfl

def FactorBound (F : Flag V) (A : Family m n) (T η : ℝ) : Prop :=
  ∀ i : Fin F.r, ∀ x, Ball F i x → ‖x‖ ≤ 1 → ∀ B, Hull A B → ∀ Y ∈ semigroup V,
    ‖F.compProj i (Y (op (growth V) B T x))‖ ≤ η

def Contact (V : Family l n) (A : Family m n) (T K : ℝ) : Prop :=
  ∃ (U : Endom n) (x : Space n), ‖U‖ ≤ K ∧ ‖x‖ ≤ 1 ∧
    (∀ M ∈ semigroup V, ‖U (M x)‖ ≤ 1) ∧
    ∃ B, Hull A B ∧ ‖U (op (growth V) B T x)‖ = 1

theorem near_contact (hK : Bound F K) (hs : Inside A V) (ht : 0 ≤ T)
    (h : ¬ FactorBound F A T η) :
    ∃ (U : Endom n) (x : Space n) (B : ℝ → Mat n ℝ), ‖U‖ ≤ K ∧ ‖x‖ ≤ 1 ∧
      (∀ M ∈ semigroup V, ‖U (M x)‖ ≤ 1) ∧ Hull A B ∧ η < ‖U (op (growth V) B T x)‖ := by
  unfold FactorBound at h
  push Not at h
  obtain ⟨i,x,hx,hn,B,hB,Y,hY,e⟩ := h
  refine ⟨sample F i Y,x,B,sample_bound hK i hY,hn,fun M hM => ?_,hB,?_⟩
  · rw [sample_apply i Y hx.1 hM]
    exact hx.2 _ ((semigroup V).mul_mem hY hM)
  rw [sample_apply i Y hx.1 (op_mem (hs.hull hB) ht)]
  exact e

omit [NeZero n] in
theorem eval_limit {U : ℕ → Endom n} {L : Endom n} {x : ℕ → Space n} {v : Space n}
    (hU : Tendsto U tailFilter (𝓝 L)) (hx : Tendsto x tailFilter (𝓝 v)) :
    Tendsto (fun j => U j (x j)) tailFilter (𝓝 (L v)) := by
  have c : Continuous (fun z : Endom n × Space n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact c.continuousAt.tendsto.comp (hU.prodMk_nhds hx)

theorem contact_of_failure (hK : Bound F K) (hs : Inside A V) (ht : 0 ≤ T)
    (h : ¬∃ η, 0 < η ∧ η < 1 ∧ FactorBound F A T η) :
    Contact V A T K := by
  choose U x B hu hx hs' hb he using fun j =>
    near_contact hK hs ht (η := Quad.level j) fun hη =>
      h ⟨_,(Quad.level_range j).1,(Quad.level_range j).2,hη⟩
  obtain ⟨L,hL⟩ := tail_limit U hu
  obtain ⟨v,hv⟩ := tail_limit x hx
  obtain ⟨D,hD,hd⟩ := compact_flow hb
  have hsup (M : Endom n) (hM : M ∈ semigroup V) : ‖L (M v)‖ ≤ 1 :=
    le_of_tendsto (eval_limit hL (M.continuous.continuousAt.tendsto.comp hv)).norm
      (Eventually.of_forall fun j => hs' j M hM)
  refine ⟨L,v,le_of_tendsto hL.norm (Eventually.of_forall hu),
    le_of_tendsto hv.norm (Eventually.of_forall hx),hsup,D,hD,
    le_antisymm (hsup _ (op_mem (hs.hull hD) ht)) ?_⟩
  exact le_of_tendsto_of_tendsto' Quad.level_limit
    (eval_limit hL (eval_limit (limit_op (hd T ht) (growth V)) hv)).norm fun j => (he j).le

theorem FactorBound.all (h : FactorBound F A T η) (hs : Inside A V) (ht : 0 ≤ T)
    (hx : Ball F i x) {B} (hb : Hull A B) (hY : Y ∈ semigroup V) :
    ‖F.compProj i (Y (op (growth V) B T x))‖ ≤ η := by
  have he := (semigroup V).mul_mem hY (op_mem (hs.hull hb) ht)
  change ‖F.compProj i ((Y * op (growth V) B T) x)‖ ≤ η
  rw [same_projection F i he x]
  exact h i _ hx.project.1 hx.project.2 B hb Y hY

end SwitchingUES.Supplement.Rank
