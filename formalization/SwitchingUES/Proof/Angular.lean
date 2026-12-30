module

public import SwitchingUES.Proof.Pulse
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Rational angular differentiation. The same clock polynomials work without division on the two isotropic axes. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open MvPolynomial Tensors
abbrev Ang := QPoly Bool

def angular (f : Ang) := X false * pderiv true f - X true * pderiv false f

def wave (p : Phase) : Ang →ₐ[ℚ] Series := aeval p.osc

theorem wave_C (p : Phase) (a : ℚ) : wave p (C a) = LaurentPolynomial.C (a:ℂ) := by
  rw [wave,aeval_C,LaurentPolynomial.C_eq_algebraMap]
  simp

@[simp] theorem wave_X (p : Phase) (b : Bool) : wave p (X b) = p.osc b := aeval_X _ _

theorem D_wave (p : Phase) (f : Ang) : D (wave p f) = wave p (angular f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [angular,D_c]
  | add f g h e =>
    have u : angular (f+g) = angular f + angular g := by
      unfold angular; rw [map_add,map_add]; ring
    rw [u,map_add,map_add,map_add,h,e]
  | mul_X f i h =>
    have u : angular (f * X i) = angular f * X i + f * angular (X i) := by
      unfold angular; rw [pderiv_mul,pderiv_mul]; ring
    have e : D (wave p (X i)) = wave p (angular (X i)) := by
      cases i <;> simp [angular,Phase.D_c,Phase.D_s]
    rw [u,map_mul,D_mul,h,e,map_add,map_mul,map_mul]

theorem ev_wave (p : Phase) (f : Ang) (t : ℝ) :
    ev t (wave p f) = aeval (p.move t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [wave_C,ev_C,aeval_C]; simp
  | add f g h e => rw [map_add,map_add,map_add,h,e]
  | mul_X f i h => rw [map_mul,map_mul,map_mul,h,wave_X,aeval_X]; rfl

theorem wave_jet (p : Phase) (f : Ang) (t : ℝ) (m : ℕ) :
    jets t (wave p f) m = aeval (p.move t) (angular^[m] f) := by
  induction m generalizing f with
  | zero => rw [jets_zero,ev_wave]; rfl
  | succ m ih =>
    change shift (jets t (wave p f)) m = _
    rw [jets_shift,D_wave,ih,Function.iterate_succ_apply]

theorem der_wave (p : Phase) (f : Ang) (t : ℝ) :
    HasDerivAt (fun s => aeval (p.move s) f) (aeval (p.move t) (angular f)) t := by
  simpa only [D_wave,ev_wave] using deriv_ev (wave p f) t

namespace Bank
variable {n : ℕ} (U : Bank n)

def tunePoly (s : Finset (Fin n)) (k : ℕ) (f : Ang) : Ang :=
  ∑ u ∈ s.powerset, C (U.wt u) * (angular^[k+2*u.card] f)

def statePoly (f : Ang) (i : Ax n) : Ang :=
  if i.2 then C ((U.w i.1 : ℚ)⁻¹) * U.tunePoly (Finset.univ.erase i.1) 0 f
    else C (((U.w i.1 : ℚ)^2)⁻¹) * U.tunePoly (Finset.univ.erase i.1) 1 f

def forcePoly (f : Ang) : Ang := U.tunePoly Finset.univ 0 f

theorem eval_tune (p : Phase) (f : Ang) (t : ℝ) (s : Finset (Fin n)) (k : ℕ) :
    aeval (p.move t) (U.tunePoly s k f) = U.tune s k (jets t (wave p f)) := by
  simp [tunePoly,tune_eq,wave_jet]

theorem eval_state (p : Phase) (f : Ang) (t : ℝ) (i : Ax n) :
    aeval (p.move t) (U.statePoly f i) = U.state (jets t (wave p f)) i := by
  rcases i with ⟨a,_|_⟩ <;> simp [statePoly,eval_tune,state_f,state_t,div_eq_inv_mul]

theorem eval_force (p : Phase) (f : Ang) (t : ℝ) :
    aeval (p.move t) (U.forcePoly f) = U.force (jets t (wave p f)) :=
  U.eval_tune _ _ _ _ _

def stateAt (f : Ang) (p : Phase) : Ax n → ℂ := fun i => aeval p (U.statePoly f i)
def forceAt (f : Ang) (p : Phase) : ℂ := aeval p (U.forcePoly f)

theorem at_move (p : Phase) (f : Ang) (t : ℝ) :
    U.stateAt f (p.move t) = U.state (jets t (wave p f)) := funext (U.eval_state p f t)

theorem at_start (p : Phase) (f : Ang) :
    U.stateAt f p = U.state (jets 0 (wave p f)) := by simpa using U.at_move p f 0

theorem vel_at (p : Phase) (f : Ang) (i : Ax n) :
    aeval p (angular (U.statePoly f i)) = U.stateAt (angular f) p i := by
  have h := der_wave p (U.statePoly f i) 0
  have e := state_der U 0 (wave p f) i
  simp only [Phase.start] at h
  rw [jets_shift,D_wave] at e
  rw [at_start]
  exact h.unique (e.congr_of_eventuallyEq (Eventually.of_forall fun r => U.eval_state p f r i))

end Bank
end SwitchingUES.Waves
