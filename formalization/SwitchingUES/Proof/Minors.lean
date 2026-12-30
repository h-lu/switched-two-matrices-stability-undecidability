module

public import SwitchingUES.Proof.Window
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Selection of a nonsingular row minor and Cramer recovery, including the polynomial identities at every singular minor. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Matrix
variable {I J : Type} [Fintype J] [DecidableEq J]

def pick {R : Type} (r : J → I) (M : Matrix I J R) : Matrix J J R := M.submatrix r id

def minor {R : Type} [CommRing R] (r : J → I) (M : Matrix I J R) : R := (pick r M).det

def nums {R : Type} [CommRing R] (r : J → I) (M : Matrix I J R) (x : I → R) : J → R :=
  (pick r M).cramer (x ∘ r)

theorem full_rows [Fintype I] {M : Matrix I J ℂ} (h : Function.Injective M.mulVec) :
    ∃ r, minor r M ≠ 0 := by
  classical
  obtain ⟨K,e,hi,hs,hl⟩ := exists_linearIndependent' ℂ M.row
  let : Fintype K := Fintype.ofInjective _ hi
  have he : Fintype.card K = Fintype.card J := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hl,Set.finrank,hs,
      ← M.rank_eq_finrank_span_row,Matrix.rank,LinearMap.finrank_range_of_inj
        (show Function.Injective M.mulVecLin from h),Module.finrank_pi]
  let u := (Fintype.equivOfCardEq he).symm
  let r := e ∘ u
  refine ⟨r,fun hz => ?_⟩
  have b : LinearIndependent ℂ (pick r M).row := hl.comp u u.injective
  obtain ⟨x,hx,hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (show (pick r M).det = 0 from hz)
  exact hx (Matrix.vecMul_injective_iff.mpr b (hu.trans (zero_vecMul _).symm))

theorem nums_eq {R : Type} [CommRing R] (r : J → I) (M : Matrix I J R) (x : J → R) :
    nums r M (M.mulVec x) = minor r M • x := by
  have e : (M.mulVec x) ∘ r = (pick r M).mulVec x := rfl
  rw [nums,e,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rfl

def solveMinor (r : J → I) (M : Matrix I J ℂ) (y : I → ℂ) :=
  (minor r M)⁻¹ • nums r M y

theorem solve_minor {r : J → I} {M : Matrix I J ℂ} (h : minor r M ≠ 0) (x : J → ℂ) :
    solveMinor r M (M.mulVec x) = x := by rw [solveMinor,nums_eq,inv_smul_smul₀ h]

end SwitchingUES.Waves
