module

public import SwitchingUES.Proof.Minors

/-! Local absolute continuity of the coefficient ratios and the a.e. criterion for a locally constant function. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open scoped Interval
variable {t : ℝ} {x y : Trace}
def LocalAC (t : ℝ) (f : Trace) :=
  ∃ a b : ℝ, a < t ∧ t < b ∧ AbsolutelyContinuousOnInterval f a b

theorem closed_around {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 t, P r) :
    ∃ a b : ℝ, a < t ∧ t < b ∧ ∀ r ∈ Icc a b, P r := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at he
  exact ⟨_,_,sub_lt_self _ hr,lt_add_of_pos_right _ hr,fun _ hu => he hu⟩

theorem CReg.between (hx : CReg x) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    AbsolutelyContinuousOnInterval x a b :=
  (hx b (ha.trans hb)).mono (by
    rw [uIcc_of_le hb,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc ha le_rfl)

private theorem inv_lip {c : ℝ} (h : 0 < c) :
    LipschitzOnWith ⟨(c*c)⁻¹,by positivity⟩ (fun z : ℂ => z⁻¹) {z | c ≤ ‖z‖} := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro z hz u hu
  change c ≤ ‖z‖ at hz
  change c ≤ ‖u‖ at hu
  have a := norm_pos_iff.mp (h.trans_le hz)
  have b := norm_pos_iff.mp (h.trans_le hu)
  rw [dist_eq_norm,inv_sub_inv a b,norm_div,norm_mul,dist_comm,dist_eq_norm]
  change ‖u-z‖ / (‖z‖ * ‖u‖) ≤ (c*c)⁻¹ * ‖u-z‖
  rw [← div_eq_inv_mul]
  gcongr

theorem CReg.ratio (hx : CReg x) (hy : CReg y) (ht : 0 < t) (hn : x t ≠ 0) :
    LocalAC t (fun r => (x r)⁻¹ * y r) := by
  have e := norm_pos_iff.mpr hn
  obtain ⟨a,b,ha,hb,h⟩ := closed_around ((lt_mem_nhds ht).and
    ((hx.at_pos ht).norm.eventually (lt_mem_nhds (half_lt_self e))))
  have le := (ha.trans hb).le
  have hu : 0 ≤ a := (h a ⟨le_rfl,le⟩).1.le
  refine ⟨a,b,ha,hb,cmul_ac ?_ (hy.between hu le)⟩
  exact (inv_lip (half_pos e)).comp_absolutelyContinuousOnInterval
    (by rw [uIcc_of_le le]; exact fun _ hr => (h _ hr).2.le) (hx.between hu le)

theorem LocalAC.der (h : LocalAC t x) :
    ∀ᶠ r in near t, HasDerivAt x (deriv x r) r := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  filter_upwards [localize (Icc_mem_nhds ha hb),
    near_ae (re_ac h).ae_differentiableAt,near_ae (im_ac h).ae_differentiableAt] with r hr h₁ h₂
  have hu : r ∈ uIcc a b := mem_uIcc.mpr (.inl hr)
  have e := (h₁ hu).hasDerivAt.ofReal_comp.add
    ((h₂ hu).hasDerivAt.ofReal_comp.mul_const Complex.I)
  have d : DifferentiableAt ℝ x r := by
    simpa [Pi.add_def,Pi.mul_def,Function.comp_def] using e.differentiableAt
  exact d.hasDerivAt

theorem LocalAC.const (h : LocalAC t x) (e : ∀ᶠ r in near t, HasDerivAt x 0 r) :
    ∀ᶠ r in 𝓝 t, x r = x t := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨A,hA,B,hB,he⟩ := mem_inf_iff.mp e
  obtain ⟨c,d,hc,hd,k⟩ := closed_around ((show ∀ᶠ r in 𝓝 t, r ∈ A from hA).and
    (Icc_mem_nhds ha hb))
  have le := (hc.trans hd).le
  have u : AbsolutelyContinuousOnInterval x c d :=
    h.mono (by rw [uIcc_of_le le,uIcc_of_le (ha.trans hb).le]; exact fun _ hr => (k _ hr).2)
  obtain ⟨z,hz⟩ := u.const_of_ae_hasDerivAt_zero (by
    rw [uIcc_of_le le]
    filter_upwards [show ∀ᵐ r, r ∈ B from hB] with r hr
    intro h
    exact (show r ∈ {s | HasDerivAt x 0 s} by rw [he]; exact ⟨(k _ h).1,hr⟩))
  rw [uIcc_of_le le] at hz
  filter_upwards [Icc_mem_nhds hc hd] with r hr
  rw [hz _ hr,hz _ ⟨hc.le,hd.le⟩]

end SwitchingUES.Waves
