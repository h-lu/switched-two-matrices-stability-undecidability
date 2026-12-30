module

public import SwitchingUES.Proof.Primitives
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Pointwise compactness on the entire half-line, with the same limit law at every horizon. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

/-- A single free ultrafilter takes the place of successive subsequences on longer intervals. -/
def tailFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance : tailFilter.NeBot := by unfold tailFilter; infer_instance

theorem tail_le : tailFilter ≤ atTop := Ultrafilter.of_le _

theorem tail_limit {E : Type} [NormedAddCommGroup E] [ProperSpace E] (f : ℕ → E)
    {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) : ∃ x, Tendsto f tailFilter (𝓝 x) := by
  have hsub : (↑(Ultrafilter.map f (Ultrafilter.of (atTop : Filter ℕ))) : Filter E) ≤
      Filter.principal (Metric.closedBall (0:E) r) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact mem_of_superset univ_mem (fun i _ => by simpa using h i)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hsub
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

theorem tail_path {E : Type} [NormedAddCommGroup E] [ProperSpace E] (f : ℕ → ℝ → E)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ r, ∀ i, ‖f i t‖ ≤ r) :
    ∃ x : ℝ → E, ∀ t, 0 ≤ t → Tendsto (fun i => f i t) tailFilter (𝓝 (x t)) := by
  refine Classical.axiomOfChoice (β := fun _ : ℝ => E) (r := fun t x => 0 ≤ t →
    Tendsto (fun i => f i t) tailFilter (𝓝 x)) ?_
  intro t
  by_cases ht : 0 ≤ t
  · obtain ⟨r,hr⟩ := h t ht
    obtain ⟨x,hx⟩ := tail_limit (fun i => f i t) hr
    exact ⟨x,fun _ => hx⟩
  exact ⟨0,fun h => (ht h).elim⟩

variable {F : ℕ → ℝ → Mat n ℝ}

theorem ae_deriv_of_lip (X : ℝ → Mat n ℝ)
    (hl : ∀ T : ℝ, 0 ≤ T → ∃ C, LipschitzOnWith C X (Icc 0 T)) :
    ∀ᵐ r ∂time, HasDerivAt X (deriv X r) r := by
  have h : ∀ᵐ r ∂volume, ∀ k : ℕ,
      r ∈ Icc (0:ℝ) k → DifferentiableWithinAt ℝ X (Icc 0 k) r := by
    apply ae_all_iff.mpr
    intro k
    obtain ⟨C,hc⟩ := hl k (Nat.cast_nonneg _)
    exact hc.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_restrict_of_ae (s := Ici 0) h,ae_time_pos] with r hr hr0
  obtain ⟨k,hk⟩ := exists_nat_gt r
  exact ((hr k ⟨hr0.le,hk.le⟩).differentiableAt (Icc_mem_nhds hr0 hk)).hasDerivAt

theorem limit_hull (h : ∀ i, Hull A (F i))
    (p : ∀ t, 0 ≤ t → Tendsto (fun i => prim (F i) t) tailFilter (𝓝 (B t))) :
    Hull A (deriv B) := by
  refine ⟨aemeasurable_deriv _ _,?_⟩
  have hd := ae_deriv_of_lip B (by
    intro T _
    refine ⟨⟨cap A,cap_nonneg A⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    exact le_of_tendsto ((p x hx.1).sub (p y hy.1)).norm
      (.of_forall fun i => (hull_cap (h i)).prim_lip hy.1 hx.1))
  filter_upwards [hd,ae_time_ge] with s hs hs0
  have hc := (finite_range A).isClosed_convexHull ℝ
  apply hc.mem_of_tendsto hs.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hc.mem_of_tendsto
    (((p (s+t) (add_nonneg hs0 (le_of_lt ht))).sub (p s hs0)).const_smul t⁻¹)
      (.of_forall fun i => prim_slope (h i) hs0 ht)

variable [NeZero n]

theorem limit_lip (h : ∀ i, Hull A (F i))
    (p : ∀ t, 0 ≤ t → Tendsto (fun i => flow (F i) t) tailFilter (𝓝 (Φ t)))
    (T : ℝ) (_ : 0 ≤ T) : ∃ C, LipschitzOnWith C Φ (Icc 0 T) := by
  refine ⟨⟨cap A * Real.exp (cap A * T),
    mul_nonneg (cap_nonneg _) (Real.exp_pos _).le⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  exact le_of_tendsto ((p x hx.1).sub (p y hy.1)).norm
    (.of_forall fun i => (hull_cap (h i)).flow_lip hy hx)

theorem limit_deriv (h : ∀ i, Hull A (F i))
    (p : ∀ t, 0 ≤ t → Tendsto (fun i => prim (F i) t) tailFilter (𝓝 (B t)))
    (q : ∀ t, 0 ≤ t → Tendsto (fun i => flow (F i) t) tailFilter (𝓝 (Φ t))) :
    ∀ᵐ r ∂time, HasDerivAt Φ (deriv B r * Φ r) r := by
  have db := ae_deriv_of_lip B (by
    intro T _
    refine ⟨⟨cap A,cap_nonneg A⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    exact le_of_tendsto ((p x hx.1).sub (p y hy.1)).norm
      (.of_forall fun i => (hull_cap (h i)).prim_lip hy.1 hx.1))
  filter_upwards [db,ae_deriv_of_lip Φ (limit_lip h q),ae_time_ge] with s ds dx hs
  have hr : Tendsto (residue B Φ s) (𝓝[>] 0) (𝓝 (deriv Φ s - deriv B s * Φ s)) :=
    dx.tendsto_slope_zero_right.sub (ds.tendsto_slope_zero_right.mul_const _)
  have hb : Tendsto (residualBound (cap A) s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (residualBound (cap A) s) := by unfold residualBound; fun_prop
    simpa [residualBound] using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hn : ‖deriv Φ s - deriv B s * Φ s‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hr.norm hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hst := add_nonneg hs (le_of_lt ht)
    have l : Tendsto (fun i => residue (prim (F i)) (flow (F i)) s t)
        tailFilter (𝓝 (residue B Φ s t)) :=
      (((q _ hst).sub (q s hs)).const_smul t⁻¹).sub
        ((((p _ hst).sub (p s hs)).const_smul t⁻¹).mul (q s hs))
    exact le_of_tendsto l.norm (.of_forall fun i => (hull_cap (h i)).residue hs ht)
  rwa [← sub_eq_zero.mp (norm_le_zero_iff.mp hn)]

theorem limit_flow (h : ∀ i, Hull A (F i))
    (p : ∀ t, 0 ≤ t → Tendsto (fun i => prim (F i) t) tailFilter (𝓝 (B t)))
    (q : ∀ t, 0 ≤ t → Tendsto (fun i => flow (F i) t) tailFilter (𝓝 (Φ t))) :
    Transition (deriv B) Φ := by
  have z : Φ 0 = 1 := by
    apply tendsto_nhds_unique (q _ le_rfl)
    exact tendsto_const_nhds.congr (fun i => (hull_cap (h i)).flow_zero.symm)
  have ac (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval Φ 0 t := by
    obtain ⟨_,hl⟩ := limit_lip h q t ht
    rw [← uIcc_of_le ht] at hl
    exact hl.absolutelyContinuousOnInterval
  have sol (v : State n) : Solves (deriv B) (fun t => (Φ t).mulVec v) := by
    refine ⟨fun t ht => mv_ac _ (ac t ht),?_⟩
    filter_upwards [limit_deriv h p q] with t hd
    rw [Matrix.mulVec_mulVec]
    exact mv_derivative _ hd
  refine ⟨z,sol,fun x hx t ht => ?_⟩
  have e := (hull_cap (limit_hull h p)).transition.2.2
  have y := e _ (sol (x 0)) t ht
  rw [z,Matrix.one_mulVec] at y
  exact (e x hx t ht).trans y.symm

/-- One law represents the limit on all horizons, even when the laws oscillate. -/
theorem compact_flow (h : ∀ i, Hull A (F i)) :
    ∃ D, Hull A D ∧ ∀ t, 0 ≤ t →
      Tendsto (fun i => flow (F i) t) tailFilter (𝓝 (flow D t)) := by
  obtain ⟨P,hp⟩ := tail_path (fun i => prim (F i))
    (fun _ ht => ⟨_,fun i => (hull_cap (h i)).prim_bound ht⟩)
  obtain ⟨X,hx⟩ := tail_path (fun i => flow (F i))
    (fun _ ht => ⟨_,fun i => (hull_cap (h i)).flow_norm ht⟩)
  have hd := limit_hull h hp
  refine ⟨_,hd,fun t ht => ?_⟩
  rw [← (hull_cap hd).flow_eq (limit_flow h hp hx) ht]
  exact hx t ht

end SwitchingUES
