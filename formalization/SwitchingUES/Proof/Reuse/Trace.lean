/- Copyright 2026 Haibo Lu. SPDX-License-Identifier: Apache-2.0
Adapted from SwitchedDAE DAE/Definitions.lean and DAE/Spectral.lean. See proof-run/records/trace.tsv and proof-run/licenses/.
Local changes: retained Op, trace, the embedding argument and its supporting estimates only. -/
module
public import SwitchingUES.Proof.Model
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace SwitchedDAE

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Op E}

/-- Trace on real continuous endomorphisms. -/
def tr (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Op E →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ E X.toLinearMap
  map_add' X Y := map_add (LinearMap.trace ℝ E) X.toLinearMap Y.toLinearMap
  map_smul' r X := map_smul (LinearMap.trace ℝ E) r X.toLinearMap

lemma idempotent_trace_zero [FiniteDimensional ℝ E] (hi : X * X = X)
    (ht : tr E X = 0) : X = 0 := by
  have hid : IsIdempotentElem X.toLinearMap := congrArg ContinuousLinearMap.toLinearMap hi
  have h0 : X.toLinearMap = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid ht
  ext x
  exact DFunLike.congr_fun h0 x

/-- Equivalent norms on the image of an algebra embedding give identical
power growth. The codomain can have larger real dimension. -/
lemma radius_embedding {R S : Type} [NormedRing R] [NormedRing S]
    [NormedAlgebra ℝ R] [NormedAlgebra ℝ S]
    [FiniteDimensional ℝ R] [FiniteDimensional ℝ S]
    (f : R →ₐ[ℝ] S) (hf : Function.Injective f) (x : R) :
    gelfandRadius (f x) = gelfandRadius x := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  apply le_antisymm
  · refine gelfandRadius_le_of_norm_pow_le ‖f.toLinearMap.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    exact f.toLinearMap.toContinuousLinearMap.le_opNorm _
  · refine gelfandRadius_le_of_norm_pow_le ‖g.toContinuousLinearMap‖ fun n => ?_
    rw [← map_pow]
    have he : g (f (x ^ n)) = x ^ n := DFunLike.congr_fun hg _
    simpa only [he] using (show ‖g (f (x ^ n))‖ ≤ ‖g.toContinuousLinearMap‖ * ‖f (x ^ n)‖ from
      g.toContinuousLinearMap.le_opNorm _)

section Matrix
open scoped Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma eigen_bound (M : Matrix n n ℂ) {z : ℂ} (h : z ∈ M.charpoly.roots) :
    ‖z‖ ≤ gelfandRadius M := by
  have hs := Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots h)
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg M),
    ← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital, ofReal_norm]
  exact le_iSup_of_le z (le_iSup_of_le hs le_rfl)

private lemma roots_count (M : Matrix n n ℂ) : M.charpoly.roots.card = Fintype.card n :=
  (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm.trans
    M.charpoly_natDegree_eq_dim

private lemma sum_roots_bound (s : Multiset ℂ) (r : ℝ)
    (h : ∀ z ∈ s, ‖z‖ ≤ r) : ‖s.sum‖ ≤ s.card * r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (s.card * r)]
    exact (norm_add_le _ _).trans (add_le_add (h _ (Multiset.mem_cons_self _ _))
      (ih fun _ hz => h _ (Multiset.mem_cons_of_mem hz)))

private lemma trace_complex_le (M : Matrix n n ℂ) :
    ‖M.trace‖ ≤ Fintype.card n * gelfandRadius M := by
  rw [Matrix.trace_eq_sum_roots_charpoly, ← roots_count M]
  exact sum_roots_bound _ _ fun _ => eigen_bound M

end Matrix

open scoped Matrix.Norms.Operator
open Module

variable [FiniteDimensional ℝ E]

/-- Scalar extension in an arbitrary real basis. -/
def complexMatrix (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Op E →ₐ[ℝ] Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp
    ((LinearMap.toMatrixAlgEquiv (finBasis ℝ E)).toAlgHom.comp
      { toFun := fun X : Op E => X.toLinearMap
        map_one' := rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl })

lemma complexMatrix_injective : Function.Injective (complexMatrix E) := by
  intro X Y h
  exact ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrixAlgEquiv (finBasis ℝ E)).injective
      (Matrix.map_injective Complex.ofReal_injective h))

lemma complexMatrix_radius (X : Op E) :
    gelfandRadius (complexMatrix E X) = gelfandRadius X :=
  radius_embedding _ complexMatrix_injective X

lemma trace_bound (X : Op E) :
    ‖tr E X‖ ≤ (finrank ℝ E : ℝ) * gelfandRadius X := by
  have he : (tr E X : ℂ) = (complexMatrix E X).trace := by
    change (LinearMap.trace ℝ E X.toLinearMap : ℂ) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E)]
    exact AddMonoidHom.map_trace Complex.ofRealHom _
  have hh := trace_complex_le (complexMatrix E X)
  rwa [← he, Complex.norm_real, Fintype.card_fin, complexMatrix_radius] at hh

end SwitchedDAE
end
