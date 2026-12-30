module

public import SwitchingUES.Proof.PhaseComparison

/-! The polynomial clock. Both complex directions, including the isotropic axes, are retained. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Complex (I)

abbrev Phase := Bool → ℂ

def phase (c w : ℂ) : Phase := fun b => if b then w else c
def angle (t : ℝ) : Phase := phase (Real.cos t) (Real.sin t)

namespace Phase

variable {p q : Phase}

def chi (p : Phase) := p false + p true * I
def psi (p : Phase) := p false - p true * I
def circle (p : Phase) := p false ^ 2 + p true ^ 2 = 1
def vel (p : Phase) := phase (-p true) (p false)

def osc (p : Phase) (b : Bool) : Series :=
  if b then mono 1 (-(p.chi*I)/2) + mono (-1) (p.psi*I/2)
  else mono 1 (p.chi/2) + mono (-1) (p.psi/2)

def move (p : Phase) (t : ℝ) : Phase := fun b => ev t (p.osc b)

@[simp] theorem phase_c (a b) : phase a b false = a := rfl
@[simp] theorem phase_s (a b) : phase a b true = b := rfl
@[simp] theorem angle_c (t) : angle t false = (Real.cos t:ℂ) := rfl
@[simp] theorem angle_s (t) : angle t true = (Real.sin t:ℂ) := rfl
@[simp] theorem vel_c (p : Phase) : p.vel false = -p true := rfl
@[simp] theorem vel_s (p : Phase) : p.vel true = p false := rfl

theorem eq_of_amp (a : p.chi = q.chi) (b : p.psi = q.psi) : p = q := by
  unfold chi at a
  unfold psi at b
  funext i
  cases i
  · linear_combination (a+b)/2
  · apply mul_right_cancel₀ Complex.I_ne_zero; linear_combination (a-b)/2

theorem prod (p : Phase) : p.chi * p.psi = p false ^ 2 + p true ^ 2 := by
  rw [chi,psi,← sq_sub_sq,mul_pow,Complex.I_sq]
  ring

theorem circle.inv (h : p.circle) : p.chi * p.psi = 1 := (prod p).trans h
theorem circle.nz (h : p.circle) : p.chi ≠ 0 := left_ne_zero_of_mul (h.inv.trans_ne one_ne_zero)
theorem circle.eq_chi (h : p.circle) (k : q.circle) (e : p.chi = q.chi) : p = q := by
  apply eq_of_amp e
  apply mul_left_cancel₀ h.nz
  rw [h.inv,e,k.inv]

@[simp] theorem chi_neg (p : Phase) : chi (-p) = - p.chi := by simp [chi]; ring
@[simp] theorem chi_scale (p : Phase) (c : ℂ) : chi (c • p) = c * p.chi := by simp [chi]; ring
@[simp] theorem psi_scale (p : Phase) (c : ℂ) : psi (c • p) = c * p.psi := by simp [psi]; ring

theorem circle.neg (h : p.circle) : circle (-p) := by simpa [circle] using h

theorem circle.of_same (h : p.circle) (k : q.circle) (e : q.chi = p.chi ∨ q.chi = -p.chi) :
    q = p ∨ q = -p := by
  rcases e with e|e
  · exact Or.inl (k.eq_chi h e)
  exact Or.inr (k.eq_chi h.neg (by rw [e,chi_neg]))

theorem D_c (p : Phase) : D (p.osc false) = -p.osc true := by
  apply LaurentPolynomial.ext
  intro j
  simp only [osc,Bool.false_eq_true,ite_false,ite_true,coeff_D,AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Finsupp.neg_apply,mono_coeff]
  by_cases a : (1:ℤ) = j
  · subst j; norm_num [freq]; ring
  by_cases b : (-1:ℤ) = j
  · subst j; norm_num [freq]; ring
  simp [a,b]

theorem D_s (p : Phase) : D (p.osc true) = p.osc false := by
  apply LaurentPolynomial.ext
  intro j
  simp only [osc,Bool.false_eq_true,ite_false,ite_true,coeff_D,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mono_coeff]
  by_cases a : (1:ℤ) = j
  · subst j; norm_num [freq]; linear_combination -p.chi / 2 * Complex.I_sq
  by_cases b : (-1:ℤ) = j
  · subst j; norm_num [freq]; linear_combination -p.psi / 2 * Complex.I_sq
  simp [a,b]

theorem der (p : Phase) (t : ℝ) (i : Bool) :
    HasDerivAt (fun r => p.move r i) ((p.move t).vel i) t := by
  have e := deriv_ev (p.osc i) t
  cases i
  · rw [D_c,map_neg] at e; exact e
  · rw [D_s] at e; exact e

theorem move_c (p : Phase) (t : ℝ) :
    p.move t false = p false * Real.cos t - p true * Real.sin t := by
  simp only [move,osc,Bool.false_eq_true,ite_false,map_add,ev_mono,freq,chi,psi]
  push_cast
  rw [show -1 * I * (t:ℂ) = -(t:ℂ) * I by ring,
    show 1 * I * (t:ℂ) = (t:ℂ) * I by ring,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg]
  linear_combination p true * Complex.sin t * Complex.I_sq

theorem move_s (p : Phase) (t : ℝ) :
    p.move t true = p true * Real.cos t + p false * Real.sin t := by
  simp only [move,osc,ite_true,map_add,ev_mono,freq,chi,psi]
  push_cast
  rw [show -1 * I * (t:ℂ) = -(t:ℂ) * I by ring,
    show 1 * I * (t:ℂ) = (t:ℂ) * I by ring,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.cos_neg,Complex.sin_neg]
  linear_combination -(p true * Complex.cos t + p false * Complex.sin t) * Complex.I_sq

@[simp] theorem start (p : Phase) : p.move 0 = p := by
  funext b; cases b <;> simp [move_c,move_s]

@[simp] theorem move_angle (a t : ℝ) : (angle a).move t = angle (a+t) := by
  funext b; cases b <;> simp [move_c,move_s,Real.cos_add,Real.sin_add]

@[simp] theorem circle_angle (t : ℝ) : circle (angle t) := by
  simp [circle,Complex.cos_sq_add_sin_sq]

theorem angle_pi (t : ℝ) : angle (t+Real.pi) = -angle t := by
  funext b; cases b <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Real.cos_add_pi,
    Real.sin_add_pi]

theorem circle.move (h : circle p) (t : ℝ) : circle (p.move t) := by
  unfold circle
  rw [move_c,move_s]
  trans (p false^2+p true^2)*((Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2)
  · ring
  rw [show p false^2+p true^2 = 1 from h]
  simp [Complex.cos_sq_add_sin_sq]

end Phase
end SwitchingUES.Waves
