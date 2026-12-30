module

/- The argument for smooth_expAt adapts OpenSwitch/Proofs/Words.lean,
Apache 2.0. See licenses/OpenSwitch-NOTICE.txt and PROOF-REUSE.md. -/

public import SwitchingSupplement.Proof.Spectral

/-! Growth of an arbitrary measurable one-mode signal, via its actual transition. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Single

variable {n : ℕ}

def alone (M : Mat n ℝ) : Family 1 n := fun _ => M

theorem d_expAt (M : Mat n ℝ) (t : ℝ) :
    HasDerivAt (expAt M) (M * expAt M t) t :=
  hasDerivAt_exp_smul_const' M t

theorem smooth_expAt (M : Mat n ℝ) : ContDiff ℝ 1 (expAt M) := by
  have h : Differentiable ℝ (expAt M) := fun r => (d_expAt M r).differentiableAt
  apply contDiff_one_iff_deriv.mpr
  refine ⟨h, ?_⟩
  rw [show deriv (expAt M) = (fun r => M * expAt M r) from funext fun r => (d_expAt M r).deriv]
  exact continuous_const.mul h.continuous

@[simp] theorem expAt_zero (M : Mat n ℝ) : expAt M 0 = 1 := by
  simp [expAt]

theorem expAt_solves (M : Mat n ℝ) (v : State n) :
    Solves (fun _ => M) (fun t => (expAt M t).mulVec v) := by
  refine ⟨fun t _ => mv_ac v (smooth_expAt M).contDiffOn.absolutelyContinuousOnInterval,
    Eventually.of_forall fun t => ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact mv_derivative v (d_expAt M t)

variable [NeZero n]

theorem constant_flow (M : Mat n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    flow (fun _ => M) t = expAt M t := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have e := (listed_cap (listed_const (alone M) 0)).transition.2.2 _ (expAt_solves M (Pi.single i 1)) t ht
  simpa only [expAt_zero, Matrix.one_mulVec, alone] using e.symm

theorem single_flow {M : Mat n ℝ} {t : ℝ} {B : ℝ → Mat n ℝ}
    (h : Listed (alone M) B) (ht : 0 ≤ t) :
    flow B t = expAt M t := by
  refine Eq.trans ((listed_cap h).ae_eq (listed_cap (listed_const (alone M) 0)) ht ?_)
    (constant_flow M ht)
  obtain ⟨σ,_,eq⟩ := h
  exact eq

theorem single_growth (M : Mat n ℝ) : growth (alone M) = abscissa M := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨k,_,_,⟨B,hB,rfl⟩,e⟩ := trace_cut.mp h
    have ht : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [single_flow hB ht,mul_comm (abscissa M),← radius_flow M ht,radius_eq] at e
    have htr := trace_radius (expAt M k)
    have hr := SwitchedDAE.radius_embedding
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).toAlgEquiv.toAlgHom
      Matrix.toEuclideanCLM.injective (expAt M k)
    exact e.not_ge (htr.trans (le_of_eq (congrArg ((n:ℝ) * ·) hr)))
  · apply le_of_not_gt
    intro h
    obtain ⟨k,_,e⟩ := growth_lt_iff_nat.mp h
    have ht : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [mul_comm,← radius_flow M ht,radius_eq] at e
    have hb := le_worst (listed_const (alone M) 0) ht
    rw [single_flow (listed_const (alone M) 0) ht] at hb
    exact e.not_ge ((gelfandRadius_le_norm _).trans hb)

theorem spectral_test (M : Mat n ℝ) : UES (alone M) ↔ ¬ BadRoot M := by
  rw [ues_iff, single_growth, ← hurwitz_iff]
  constructor
  · rintro h ⟨u,v,hu,hv⟩
    have hh := h _ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hv)
    exact hu.not_gt (by simpa using hh)
  intro h z hz
  exact lt_of_not_ge fun e => h ⟨z.re,z.im,e,by
    rw [Complex.re_add_im]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz⟩

-- Share the generated equations across downstream imports.
attribute [local simp] eig.eq_1

end SwitchingUES.Supplement.Single
