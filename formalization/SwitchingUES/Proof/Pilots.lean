module

public import SwitchingUES.Proof.Bands

/-! Two nonzero pilot harmonics with fixed rational scale. The lower frequencies contain the orientation and edge data only. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Complex (I)

def bandSize (n : ℕ) := 2*n+6
def marker (n : ℕ) (c w : Series) := w * c^(2*n+5)

namespace Phase
variable (p : Phase)

theorem cosine_step (f : Series) (j : ℤ) :
    (p.osc false * f).coeff j =
      p.chi/2 * f.coeff (j-1) + p.psi/2 * f.coeff (j+1) := by
  simp only [osc,Bool.false_eq_true,ite_false,add_mul,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,mono,AddMonoidAlgebra.coeff_single_mul_apply]
  rw [show -1 + j = j-1 by omega,show -(-1) + j = j+1 by omega]

theorem mono_band (m : ℕ) : Band (p.osc true * p.osc false ^ m) (m+1) :=
  ((Band.clock p _).mul ((Band.clock p _).pow _)).mono (by omega)

theorem lead (m : ℕ) :
    (p.osc true * p.osc false ^ m).coeff (m+1) = -I * (p.chi/2) ^ (m+1) := by
  induction m with
  | zero => norm_num [osc]; ring
  | succ m ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ (p.osc false),cosine_step,Nat.cast_succ,
      add_sub_cancel_right,ih,(p.mono_band m).1 _ (by omega),mul_zero,add_zero,
      pow_succ _ (m+1)]
    ring

theorem second_raw (m : ℕ) :
    (p.osc true * p.osc false ^ (m+1)).coeff m =
      -(m:ℂ)*I * (p.chi/2)^(m+1) * (p.psi/2) := by
  induction m with
  | zero =>
    rw [pow_one,mul_comm,cosine_step]
    norm_num [osc]
    ring
  | succ m ih =>
    rw [pow_succ _ (m+1),← mul_assoc,mul_comm _ (p.osc false),cosine_step,Nat.cast_succ,
      add_sub_cancel_right,ih,← Nat.cast_succ (R := ℤ),p.lead,Nat.cast_succ,
      pow_succ _ (m+1)]
    ring

theorem second (h : p.circle) (m : ℕ) :
    (p.osc true * p.osc false ^ (m+1)).coeff m =
      -(m:ℂ)*I * (p.chi/2)^m / 4 := by
  rw [second_raw,pow_succ]
  linear_combination - (m:ℂ)*I*(p.chi/2)^m/4 * h.inv

end Phase

def firstPilot (n : ℕ) : ℂ := -I / 2^(bandSize n)
def nextPilot (n : ℕ) : ℂ := -((2*n+4:ℕ):ℂ) * I / 2^(2*n+4) / 4

variable {n k : ℕ} {p : Phase}

theorem first_ne (n : ℕ) : firstPilot n ≠ 0 := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
  (pow_ne_zero _ (by norm_num))

theorem next_ne (n : ℕ) : nextPilot n ≠ 0 := by
  unfold nextPilot
  apply div_ne_zero _ (by norm_num)
  apply div_ne_zero _ (pow_ne_zero _ (by norm_num))
  apply mul_ne_zero _ Complex.I_ne_zero
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

theorem first_marker (n : ℕ) (p : Phase) :
    (marker n (p.osc false) (p.osc true)).coeff (bandSize n) =
      firstPilot n * p.chi ^ (bandSize n : ℤ) := by
  rw [marker,firstPilot,zpow_natCast]
  change (p.osc true * p.osc false ^ (2*n+5)).coeff (↑(2*n+5:ℕ)+1) = _
  rw [p.lead,div_pow]
  unfold bandSize; ring

theorem next_marker (n : ℕ) (h : p.circle) :
    (marker n (p.osc false) (p.osc true)).coeff ((bandSize n:ℤ)-2) =
      nextPilot n * p.chi ^ ((bandSize n : ℤ)-2) := by
  rw [show (bandSize n : ℤ)-2 = ((2*n+4:ℕ):ℤ) by unfold bandSize; omega, marker,
    nextPilot,zpow_natCast,p.second h (2*n+4),div_pow]
  ring

theorem high_marker (n : ℕ) (p : Phase) :
    Band (marker n (p.osc false) (p.osc true)) (bandSize n) :=
  (p.mono_band _).mono (by unfold bandSize; omega)

end SwitchingUES.Waves
