module

public import SwitchingUES.Proof.Parameter

/-! Rational harmonic polynomials for the two clock observations. The even frequency is that of a specified plane of the same bank. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open MvPolynomial Tensors Pencils

def harmonic : ℕ → Bool → Ang
  | 0, b => if b then 0 else 1
  | m+1, b =>
      if b then harmonic m true * X false + harmonic m false * X true
      else harmonic m false * X false - harmonic m true * X true

def oscillator (m : ℕ) (t : ℝ) (b : Bool) :=
  if b then Real.sin (m*t) else Real.cos (m*t)

theorem harmonic_value (t : ℝ) (m : ℕ) (b : Bool) :
    aeval (reVec (angle t)) (harmonic m b) = oscillator m t b := by
  induction m generalizing b with
  | zero => cases b <;> simp [harmonic,oscillator]
  | succ m ih =>
    cases b <;>
      simp only [harmonic,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub,map_mul,
        aeval_X,ih,oscillator,reVec,Phase.angle_c,Phase.angle_s,Complex.ofReal_re,
        Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add]

variable {n : ℕ} (U : Bank n)
namespace Bank

def wheel (t : ℝ) := oscillator (U.w U.base) t
def spoke (t : ℝ) (i : Ax n) := if i.1 = U.base then U.wheel t i.2 else 0

def wheelPoly (b : Bool) : QPoly (GridIx n) := rename project (harmonic (U.w U.base) b)
def spokePoly (i : Ax n) : QPoly (GridIx n) := if i.1 = U.base then U.wheelPoly i.2 else 0

theorem wheel_pi (t : ℝ) : U.wheel (t+Real.pi) = U.wheel t := by
  funext b
  simp only [wheel,oscillator,mul_add,Real.sin_add_nat_mul_pi,Real.cos_add_nat_mul_pi,
    (U.even U.base).neg_one_pow,one_mul]

theorem spoke_pi (t : ℝ) : U.spoke (t+Real.pi) = U.spoke t := by
  funext i; simp only [spoke,wheel_pi]

theorem wheel_value (x : Ax n → ℂ) (z : ℂ) (t : ℝ) (b : Bool) :
    aeval (reVec (showAt x z (angle t))) (U.wheelPoly b) = U.wheel t b := by
  have e : reVec (showAt x z (angle t)) ∘ project = reVec (angle t) := by
    funext i; simp only [reVec,Function.comp_apply,project,show_p]
  rw [wheelPoly,aeval_rename,e,harmonic_value]; rfl

theorem spoke_value (x : Ax n → ℂ) (z : ℂ) (t : ℝ) (i : Ax n) :
    aeval (reVec (showAt x z (angle t))) (U.spokePoly i) = U.spoke t i := by
  rw [spokePoly,spoke]; split <;> simp [wheel_value]

theorem see (t : ℝ) : U.chain.obs (U.spoke t) = U.wheel t false := by
  simp [obs_eq,spoke]

theorem wheel_der (a t : ℝ) :
    DAt (fun r => U.wheel (a+r)) (U.chain.rot (U.wheel (a+t))) t := by
  have e := ((hasDerivAt_id' t).const_add a).const_mul (U.w U.base:ℝ)
  rintro (_|_)
  · simpa [wheel,oscillator,chain,Chain.rot,Function.comp_def,mul_comm] using
      (Real.hasDerivAt_cos _).comp t e
  · simpa [wheel,oscillator,chain,Chain.rot,Function.comp_def,mul_comm] using
      (Real.hasDerivAt_sin _).comp t e

theorem spoke_der (a t : ℝ) :
    DAt (fun r => U.spoke (a+r)) (U.chain.A (U.spoke (a+t))) t := by
  rintro ⟨j,b⟩
  by_cases he : j = U.base
  · subst j
    simpa [spoke,chain,Chain.rot] using U.wheel_der a t b
  · simp [spoke,chain,he]; exact hasDerivAt_const _ _

theorem wheel_cont (a : ℝ) : Continuous (fun t => U.wheel (a+t) false) := by
  simp only [wheel,oscillator,Bool.false_eq_true,ite_false]; fun_prop

theorem at_pi : U.wheel Real.pi false = 1 := by
  simp [wheel,oscillator,Real.cos_nat_mul_pi,(U.even U.base).neg_one_pow]

end Bank
end SwitchingUES.Waves
