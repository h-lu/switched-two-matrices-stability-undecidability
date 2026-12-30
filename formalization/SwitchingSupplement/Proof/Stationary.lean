module

public import SwitchingSupplement.Proof.Single
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rational certificate for an imaginary-axis obstruction. It does not require algebraic root isolation. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Single

open scoped ComplexConjugate
variable {n : ℕ}

def stationary (M X : Mat n ℚ) : Prop := X ≠ 0 ∧ M * X + X * M.transpose = 0

/-- At a purely imaginary eigenvalue the outer product with the conjugate
eigenvector is stationary. Extract one nonzero rational component by duality. -/
theorem imaginary {M : Mat n ℚ} {z : ℂ}
    (hz : z ∈ eig (M.map fun a => (a : ℝ))) (he : z.re = 0) :
    ∃ X, stationary M X := by
  let B := M.map fun a => (a : ℂ)
  have hb : z ∈ spectrum ℂ B := by
    simpa [eig,Matrix.map_map,Function.comp_def,B] using hz
  obtain ⟨x,hx,heig⟩ := matrix_spectrum_iff.mp hb
  let y := fun i => conj (x i)
  have heig' : B.mulVec y = conj z • y := by
    funext j
    have e := congrArg (fun f => conj (f j)) heig
    simpa [B,y, Matrix.mulVec,dotProduct] using e
  let W := Matrix.vecMulVec x y
  have eq : B * W + W * B.transpose = 0 := by
    unfold W
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,
      heig,heig',Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,← add_smul,
      Complex.add_conj,he,mul_zero,Complex.ofReal_zero,zero_smul]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hp : W i i ≠ 0 := mul_ne_zero hi ((map_ne_zero (conj : ℂ →+* ℂ)).mpr hi)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hp
  refine ⟨W.map f,fun h => hf (congrArg (fun N : Mat n ℚ => N i i) h),?_⟩
  ext a b
  have h := congrArg (fun N : Mat n ℂ => f (N a b)) eq
  change f ((B * W + W * B.transpose) a b) = f 0 at h
  simp only [B, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, map_add, map_sum, map_zero] at h
  have cast (q : ℚ) (w : ℂ) : f ((q:ℂ) * w) = q * f w := by
    simpa only [Rat.smul_def, Rat.cast_id] using f.map_smul q w
  simpa only [cast, mul_comm (W _ _) (_ : ℂ), Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.map_apply,Matrix.zero_apply,mul_comm (f (W _ _))] using h

theorem stationary_invariant {M X : Mat n ℝ} (e : M * X + X * M.transpose = 0) (t : ℝ) :
    expAt M t * X * (expAt M t).transpose = X := by
  let F := fun s => expAt M s * X * expAt M.transpose s
  have h (s : ℝ) : HasDerivAt F 0 s := by
    have h₁ : HasDerivAt (expAt M) (expAt M s * M) s := hasDerivAt_exp_smul_const M s
    have h₂ := (h₁.mul_const X).mul (d_expAt M.transpose s)
    have eq := congrArg (fun W => expAt M s * W * expAt M.transpose s) e
    simp only [mul_add,add_mul,Matrix.mul_assoc,mul_zero,zero_mul] at eq
    rw [mul_assoc (expAt M s) M, mul_assoc, mul_assoc, mul_assoc, eq] at h₂
    exact h₂
  have hc := is_const_of_deriv_eq_zero (f := F) (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa [F,expAt,← Matrix.exp_transpose, Matrix.transpose_smul] using hc

variable [NeZero n]

theorem stationary_obstructs {M X : Mat n ℚ} (h : stationary M X) :
    ¬ UES (alone (M.map fun a => (a : ℝ))) := by
  let R : ℚ →+* ℝ := Rat.castHom ℝ
  let B := R.mapMatrix (m := Fin n) M
  let Y := R.mapMatrix (m := Fin n) X
  have hy : Y ≠ 0 := by
    intro he
    apply h.1
    ext i j
    have hh : (X i j : ℝ) = 0 := congrArg (fun N : Mat n ℝ => N i j) he
    exact_mod_cast hh
  have he : B * Y + Y * B.transpose = 0 := by
    have e := congrArg (R.mapMatrix (m := Fin n)) h.2
    rw [map_add,map_mul,map_mul,map_zero] at e
    exact e
  change ¬ UES (alone B)
  rw [ues_iff,growth_lt_iff_nat]
  rintro ⟨k,_,hk⟩
  rw [zero_mul,Real.exp_zero] at hk
  have hu := (le_worst (listed_const (alone B) 0) (Nat.cast_nonneg k)).trans_lt hk
  rw [single_flow (listed_const (alone B) 0) (Nat.cast_nonneg k)] at hu
  have hY : 0 < ‖Y‖ := norm_pos_iff.mpr hy
  have hs : ‖expAt B k * Y‖ < ‖Y‖ :=
    (norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_left hY hu)
  have hc := norm_mul_le (expAt B k * Y) (expAt B k).transpose
  rw [stationary_invariant he,norm_transpose] at hc
  exact hs.not_ge (hc.trans (mul_le_of_le_one_right (norm_nonneg _) hu.le))

end SwitchingUES.Supplement.Single
