module

public import SwitchingUES.Proof.Projections

/-! Matching the scales using derivatives at positive times. No differentiation of the measurable input is involved. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
namespace Scalar

variable {S : Scalar I J D} {v : Law} {s ρ t a b c : ℝ}
    {x : ℝ → Vec (Space I J)} {T : ℝ → Vec I}


structure Scales (S : Scalar I J D) (s : ℝ) (v : Law) (x : ℝ → Vec (Space I J))
    (T : ℝ → Vec I) (a b c : ℝ) : Prop extends S.Solution s v x where
  A : ∀ t, 0 ≤ t → x t ∘ tx = a • T t
  B : ∀ t, 0 ≤ t → x t ∘ ty = b • T t
  C : ∀ t, 0 ≤ t → x t ∘ th = c • T t

namespace Scales
variable (h : S.Scales s v x T a b c)
include h

theorem px_eq (ht : 0 ≤ t) :
    x t ∘ px = a • S.P (T t) + a • S.E (T t) := by
  funext j
  change x t (px j) = _
  rw [(h.rows t ht).eqPX,h.A _ ht]
  exact congrArg₂ (· + ·) ((S.ratP j).scale _ _) ((S.ratE j).scale _ _)

theorem zx_eq (ht : 0 ≤ t) : x t zx = a * S.Z (T t) := by
  rw [(h.rows t ht).eqZX,h.A _ ht,S.ratZ.scale]

theorem zy_eq (ht : 0 ≤ t) : x t zy = -(c * S.Z (T t)) := by
  rw [(h.rows t ht).eqZY,h.C _ ht,S.ratZ.scale]

theorem r_eq (ht : 0 ≤ t) : x t ∘ rr = b • S.R (T t) := by
  funext j
  change x t (rr j) = _
  rw [(h.rows t ht).eqR,h.B _ ht]
  exact (S.ratR j).scale _ _

theorem first (ht : 0 < t) (hj : S.Jets v T t)
    (hd : DAt x (S.free.act s (v t) (x t)) t) :
    (b-a) * (v t * S.R (T t) false) = 0 := by
  have dz := hd zx
  have hr : x t (rr false) = b * S.R (T t) false := congrFun (h.r_eq ht.le) _
  rw [act_zx,h.px_eq ht.le,hr,S.U.ratObs.plus,S.U.ratObs.scale,S.U.ratObs.scale,hj.obs] at dz
  have d : HasDerivAt (fun t => x t zx) (a * -(v t * S.U.obs (S.P (T t)))) t := by
    apply (hj.z.const_mul a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hr using h.zx_eq hr.le
  linear_combination dz.unique d

theorem second (ht : 0 < t) (hj : S.Jets v T t)
    (hd : DAt x (S.free.act s (v t) (x t)) t) :
    (c-(1+s)*a) * (v t * S.Z (T t)) = 0 := by
  have dr := hd (rr false)
  have rot : S.U.rot (b • S.R (T t)) false = b * S.U.rot (S.R (T t)) false :=
    (S.U.ratRot _).scale _ _
  rw [act_rf,h.r_eq ht.le,h.zy_eq ht.le,h.zx_eq ht.le,rot] at dr
  have d : HasDerivAt (fun t => x t (rr false)) (b * S.U.rot (S.R (T t)) false) t := by
    apply ((hj.r false).const_mul b).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hr using congrFun (h.r_eq hr.le) _
  linear_combination dr.unique d

theorem matched (hg : S.Rigid v T ρ) :
    a = b ∧ c = (1+s)*a ∧ c = (1+ρ)*b ∧ a ≠ 0 := by
  have hab : a = b := by
    by_contra e
    apply hg.movingR
    filter_upwards [ae_time_pos,hg.jets,h.motion.der] with t ht hj hd
    exact (mul_eq_zero.mp (h.first ht hj hd)).resolve_left (sub_ne_zero.mpr (Ne.symm e))
  have hc : c = (1+s)*a := by
    by_contra e
    apply hg.movingZ
    filter_upwards [ae_time_pos,hg.jets,h.motion.der] with t ht hj hd
    exact (mul_eq_zero.mp (h.second ht hj hd)).resolve_left (sub_ne_zero.mpr e)
  have hb : c = (1+ρ)*b := by
    obtain ⟨t,ht,hne⟩ := hg.detect
    have he := (h.rows t ht).readout
    rw [h.C _ ht,h.B _ ht,S.rat₀.scale,S.rat₀.scale,S.rat₁.scale,hg.readout _ ht] at he
    apply mul_right_cancel₀ hne
    rw [he]
    ring
  refine ⟨hab,hc,hb,fun ha => h.ne ?_⟩
  apply (h.rows 0 le_rfl).zero
  · rw [h.A _ le_rfl,ha,zero_smul]
  · rw [h.B _ le_rfl,← hab,ha,zero_smul]
  · rw [h.C _ le_rfl,hc,ha,mul_zero,zero_smul]

end Scales

theorem Solution.parameter (h : S.Solution s v x) (hg : S.Rigid v T ρ) : s = ρ := by
  obtain ⟨a,ha⟩ := hg.spans _ h.Xquiet
  obtain ⟨b,hb⟩ := hg.spans _ h.Yquiet
  obtain ⟨c,hc⟩ := hg.spans _ h.Hquiet
  have hscale : S.Scales s v x T a b c := ⟨h,ha,hb,hc⟩
  obtain ⟨e₁,e₂,e₃,hne⟩ := hscale.matched hg
  rw [← e₁] at e₃
  exact add_left_cancel (mul_right_cancel₀ hne (e₂.symm.trans e₃))

end Scalar
end SwitchingUES.Pencils
