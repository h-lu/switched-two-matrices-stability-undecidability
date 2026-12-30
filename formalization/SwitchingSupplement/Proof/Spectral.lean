/- Copyright 2026 Haibo Lu. SPDX-License-Identifier: Apache-2.0
Adapted from the pinned OpenSwitch Statement, Radius and Spectral modules.
Uses the reviewed real matrix type and the existing SwitchedDAE radius embedding.
See licenses/OpenSwitch-NOTICE.txt and PROOF-REUSE.md. -/
module

public import SwitchingSupplement.Proof.Model
public import SwitchingUES.Proof.TraceCut
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Spectral abscissa and spectral mapping for the real constant-coefficient flow. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace SwitchingUES.Supplement.Single

variable {d : ℕ}

/-- The complex spectrum of a real matrix. -/
def eig (B : Mat d ℝ) : Set ℂ := spectrum ℂ (B.map Complex.ofReal)

/-- The maximum real part of a complex eigenvalue, used in positive dimensions. -/
def abscissa (B : Mat d ℝ) : ℝ := sSup (Complex.re '' eig B)

/-- Spectral radius in positive dimension. -/
def radius (B : Mat d ℝ) : ℝ := sSup ((fun z : ℂ => ‖z‖) '' eig B)

/-- Strict stability of a constant generator. -/
def Hurwitz (B : Mat d ℝ) : Prop := ∀ z ∈ eig B, z.re < 0

/-- The transition during one constant hold. -/
def expAt (B : Mat d ℝ) (t : ℝ) : Mat d ℝ := NormedSpace.exp (t • B)

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def complexify : Mat d ℝ →ₐ[ℝ] CMat d := (Algebra.ofId ℝ ℂ).mapMatrix

theorem complexify_inj : Function.Injective (complexify (d := d)) :=
  Matrix.map_injective Complex.ofReal_injective

theorem eig_def (B : Mat d ℝ) : eig B = spectrum ℂ (complexify B) := rfl

theorem eig_compact (B : Mat d ℝ) : IsCompact (eig B) :=
  spectrum.isCompact (𝕜 := ℂ) (complexify B)

theorem complex_radius (B : Mat d ℝ) :
    spectralRadius ℂ (complexify B) = ENNReal.ofReal (gelfandRadius B) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, SwitchedDAE.radius_embedding _ complexify_inj]

theorem eig_bound {B : Mat d ℝ} {z : ℂ} (hz : z ∈ eig B) : ‖z‖ ≤ gelfandRadius B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg B), ← complex_radius,
    spectralRadius_eq_of_unital]
  exact le_iSup₂_of_le z hz (by rw [ENNReal.coe_nnreal_eq]; exact le_rfl)

section
variable [NeZero d]

theorem eig_nonempty (B : Mat d ℝ) : (eig B).Nonempty :=
  spectrum.nonempty (complexify B)

theorem eig_max (B : Mat d ℝ) : ∃ z ∈ eig B, ‖z‖ = gelfandRadius B := by
  obtain ⟨z,hz,he⟩ := spectrum.exists_nnNorm_eq_spectralRadius (complexify B)
  rw [complex_radius, ENNReal.coe_nnreal_eq] at he
  exact ⟨z,hz,(ENNReal.ofReal_eq_ofReal_iff (norm_nonneg z) (gelfandRadius_nonneg B)).mp he⟩

theorem radius_eq (B : Mat d ℝ) : radius B = gelfandRadius B :=
  IsGreatest.csSup_eq ⟨eig_max B, by rintro _ ⟨z,hz,rfl⟩; exact eig_bound hz⟩

end

abbrev CVec (d : ℕ) := Fin d → ℂ

theorem matrix_spectrum_iff {B : CMat d} {z : ℂ} :
    z ∈ spectrum ℂ B ↔ ∃ x : CVec d, x ≠ 0 ∧ B.mulVec x = z • x := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    exact ⟨x,hx.2,hx.apply_eq_smul⟩
  · rintro ⟨x,hx,h⟩
    have h' : x ∈ Module.End.eigenspace (Matrix.toLin' B) z :=
      Module.End.mem_eigenspace_iff.mpr h
    rw [Module.End.hasEigenvalue_iff]
    intro he
    rw [he] at h'
    exact hx h'

theorem joint_vector {B C : CMat d} {z : ℂ} (hc : Commute B C)
    (hz : z ∈ spectrum ℂ C) :
    ∃ w : ℂ, w ∈ spectrum ℂ B ∧ ∃ x : CVec d, x ≠ 0 ∧
      B.mulVec x = w • x ∧ C.mulVec x = z • x := by
  let V := Module.End.eigenspace (Matrix.toLin' C) z
  have hne : V ≠ ⊥ := by
    rwa [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff] at hz
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hrest : ∀ x ∈ V, (Matrix.toLin' B) x ∈ V := by
    intro x hx
    have he : C.mulVec x = z • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,hc.symm.eq,
      ← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  obtain ⟨w,hw⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hrest)
  obtain ⟨v,hv⟩ := hw.exists_hasEigenvector
  have hv' : (v:CVec d) ≠ 0 := fun hh => hv.2 (Subtype.ext hh)
  have hb : B.mulVec v.val = w • v.val := congrArg Subtype.val hv.apply_eq_smul
  exact ⟨w,matrix_spectrum_iff.mpr ⟨v,hv',hb⟩,v,hv',hb,
    Module.End.mem_eigenspace_iff.mp v.property⟩

theorem exp_mulVec_eigen {B : CMat d} {z : ℂ} {x : CVec d} (h : B.mulVec x = z • x) :
    (NormedSpace.exp B).mulVec x = Complex.exp z • x := by
  let f : CMat d →L[ℂ] CVec d := LinearMap.toContinuousLinearMap
    { toFun := fun M => M.mulVec x
      map_add' := fun M N => Matrix.add_mulVec M N x
      map_smul' := fun a M => Matrix.smul_mulVec a M x }
  let g : ℂ →L[ℂ] CVec d := (1 : ℂ →L[ℂ] ℂ).smulRight x
  have hp (n : ℕ) : f (B^n) = g (z^n) := by
    change (B^n).mulVec x = z^n • x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h,
        smul_smul,pow_succ]
  change f (NormedSpace.exp B) = g (Complex.exp z)
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum ℂ,NormedSpace.exp_eq_tsum ℂ,
    f.map_tsum (NormedSpace.expSeries_summable' B),
    g.map_tsum (NormedSpace.expSeries_summable' z)]
  simp only [map_smul,hp]

theorem complexify_exp (B : Mat d ℝ) :
    complexify (NormedSpace.exp B) = NormedSpace.exp (complexify B) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d ℝ)
  exact NormedSpace.map_exp complexify complexify.toLinearMap.continuous_of_finiteDimensional B

theorem complexify_smul (t : ℝ) (B : Mat d ℝ) :
    complexify (t • B) = (t:ℂ) • complexify B := by
  ext
  simp [complexify]

theorem eig_flow (B : Mat d ℝ) (t : ℝ) :
    eig (expAt B t) = (fun z => Complex.exp (t*z)) '' eig B := by
  rw [expAt,eig_def,complexify_exp,complexify_smul,eig_def]
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,x,hx,h₁,h₂⟩ := joint_vector
      (((Commute.refl (complexify B)).smul_right (t:ℂ)).exp_right) hz
    exact ⟨w,hw,smul_left_injective ℂ hx
      ((exp_mulVec_eigen (show ((t:ℂ) • complexify B).mulVec x = (t*w) • x by
        rw [Matrix.smul_mulVec,h₁,smul_smul])).symm.trans h₂)⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,he⟩ := matrix_spectrum_iff.mp hw
    exact matrix_spectrum_iff.mpr ⟨x,hx,exp_mulVec_eigen (by rw [Matrix.smul_mulVec,he,smul_smul])⟩

variable [NeZero d]

theorem abscissa_max (B : Mat d ℝ) : IsGreatest (Complex.re '' eig B) (abscissa B) := by
  obtain ⟨z,hz,h⟩ := (eig_compact B).exists_isMaxOn (eig_nonempty B)
    Complex.continuous_re.continuousOn
  have hg : IsGreatest (Complex.re '' eig B) z.re :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact h hw⟩
  rwa [abscissa,hg.csSup_eq]

theorem eig_le_abscissa {B : Mat d ℝ} {z : ℂ} (hz : z ∈ eig B) : z.re ≤ abscissa B :=
  (abscissa_max B).2 ⟨z,hz,rfl⟩

theorem hurwitz_iff {B : Mat d ℝ} : Hurwitz B ↔ abscissa B < 0 := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := (abscissa_max B).1
    exact he ▸ h z hz
  · exact fun h _ hz => (eig_le_abscissa hz).trans_lt h

theorem radius_flow (B : Mat d ℝ) {t : ℝ} (ht : 0 ≤ t) :
    radius (expAt B t) = Real.exp (t * abscissa B) := by
  obtain ⟨z,hz,he⟩ := (abscissa_max B).1
  rw [radius,eig_flow,← he]
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨_,⟨z,hz,rfl⟩,by simp [Complex.norm_exp]⟩
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    simp only [Complex.norm_exp, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((eig_le_abscissa hw).trans_eq he.symm) ht

end SwitchingUES.Supplement.Single
