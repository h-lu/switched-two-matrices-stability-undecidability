module

public import SwitchingSupplement.Proof.Inward
public import SwitchingUES.Proof.Scheme

/-! A finite set of rational centers inside the gauge ball, with explicit room for strictly positive barycentric coefficients. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open PolyLyap Pencils
variable {n : ℕ} [NeZero n]

abbrev RationalPoint (n : ℕ) := Fin n → ℚ

def toReal (q : RationalPoint n) : State n := fun i => (q i : ℝ)

omit [NeZero n] in
theorem dense : DenseRange (@toReal n) :=
  DenseRange.piMap (X := fun _ => ℚ) (Y := fun _ => ℝ)
    (f := fun _ => Rat.cast) fun _ => Rat.denseRange_cast

theorem radius (g : Gauge n) :
    ∃ δ : ℚ, 0 < (δ:ℝ) ∧ ∀ i, g.val ((δ:ℝ) • pin i) ≤ 1 := by
  have h : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, g.val (r • pin i) < 1 := by
    rw [Filter.eventually_all]
    intro i
    apply ((g.cont.comp (continuous_id.smul (continuous_const (y := pin i)))).continuousAt).eventually
      (gt_mem_nhds _)
    simp
  obtain ⟨a,ha,e⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨δ,hδ,d⟩ := exists_rat_btwn ha
  exact ⟨δ,hδ,fun i => (e (show (δ:ℝ) ∈ Metric.ball (0:ℝ) a by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ]) i).le⟩

variable {g : Gauge n} {r θ ε : ℝ}

theorem center (r0 : 0 ≤ r) (lt : r < θ) (e : 0 < ε) {x : State n}
    (h : g.val x ≤ r) : ∃ q : RationalPoint n,
      g.val (toReal q) < 1 ∧ ‖x - θ • toReal q‖ < ε := by
  have a := r0.trans_lt lt
  apply dense.exists_mem_open (s := {y | g.val y < 1} ∩ {y | ‖x - θ • y‖ < ε})
  · exact (isOpen_lt g.cont continuous_const).inter (isOpen_lt
      (show Continuous fun y : State n => ‖x - θ • y‖ by fun_prop) continuous_const)
  refine ⟨θ⁻¹ • x,?_,?_⟩
  · change g.val _ < _
    rw [g.scale,abs_of_pos (inv_pos.mpr a),inv_mul_lt_iff₀ a,mul_one]
    exact h.trans_lt lt
  change ‖x - θ • θ⁻¹ • x‖ < _
  rwa [smul_inv_smul₀ a.ne',sub_self,norm_zero]

theorem net (g : Gauge n) (r0 : 0 ≤ r) (lt : r < θ) (e : 0 < ε) :
    ∃ F : Finset (RationalPoint n), F.Nonempty ∧ (∀ q ∈ F, g.val (toReal q) ≤ 1) ∧
      ∀ y, g.val y ≤ r → ∃ q ∈ F, ‖y - θ • toReal q‖ < ε := by
  let S := {q : RationalPoint n | g.val (toReal q) < 1}
  let U (q : RationalPoint n) := {y : State n | ‖y - θ • toReal q‖ < ε}
  have b : ball g r ⊆ ⋃ q ∈ S, U q := by
    intro y hy
    obtain ⟨q,hq,z⟩ := center r0 lt e (g := g) (x := y) hy
    exact mem_iUnion₂.mpr ⟨q,hq,z⟩
  have o (q) : IsOpen (U q) :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  obtain ⟨F,hF,f,c⟩ := (compact_ball g r).elim_finite_subcover_image (fun i _ => o i) b
  obtain ⟨u,hu,_⟩ := mem_iUnion₂.mp (c (show (0:State n) ∈ ball g r from g.zero.le.trans r0))
  refine ⟨f.toFinset,⟨u,f.mem_toFinset.mpr hu⟩,fun q hq =>
    (show g.val (toReal q) < 1 from hF (f.mem_toFinset.mp hq)).le,fun y hy => ?_⟩
  obtain ⟨q,hq,u⟩ := mem_iUnion₂.mp (c (show y ∈ ball g r from hy))
  exact ⟨q,f.mem_toFinset.mpr hq,u⟩

end SwitchingUES.Supplement.Positive
