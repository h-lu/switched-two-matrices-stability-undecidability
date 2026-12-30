module

public import SwitchingUES.Proof.Angular

/-! A rational family of columns, the phase-independent edge variables and the forced rotation state. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open MvPolynomial Tensors

variable {n k : ℕ}

def branchPoly (n j : ℕ) (c w : Ang) := (1+c)^n * w^(2*j+1)
def rawPoly (n : ℕ) (i : Slot k) : Ang :=
  i.elim (X true ^ (2*n+1)) (fun a =>
    if a.1 then branchPoly n a.2.val (-X false) (-X true)
    else branchPoly n a.2.val (X false) (X true))

def markerPoly (n : ℕ) : Ang := X true * X false^(2*n+5)

def Gain.guidePoly (S : Gain) (n : ℕ) : Ang :=
  C S.eps + C (S.eps*S.eta) * markerPoly n

def Gain.columnPoly (S : Gain) (n : ℕ) (i : Slot k) : Ang :=
  C (S.weight i) * rawPoly n i

theorem wave_marker (p : Phase) (n : ℕ) : wave p (markerPoly n) =
    marker n (p.osc false) (p.osc true) := by simp [markerPoly,marker]

theorem wave_raw (p : Phase) (i : Slot k) (n : ℕ) :
    wave p (rawPoly n i) = clockRow n p i := by
  rcases i with _|⟨_|_,j⟩ <;>
    simp [rawPoly,clockRow,raw,datum,branchPoly,branch]

theorem Gain.wave_guide (S : Gain) (p : Phase) (n : ℕ) :
    wave p (S.guidePoly n) = S.guide n p := by
  rw [guidePoly,map_add,map_mul,wave_marker,wave_C,wave_C,guide,LaurentPolynomial.smul_eq_C_mul]

theorem Gain.wave_column (S : Gain) (p : Phase) (n : ℕ) (i : Slot k) :
    wave p (S.columnPoly n i) = S.column n p i := by
  rw [columnPoly,map_mul,wave_C,wave_raw,column,LaurentPolynomial.smul_eq_C_mul]

structure Setup (n k : ℕ) where
  U : Bank n
  S : Gain
  big : large n k
  span : U.N = bandSize n

namespace Setup
variable (B : Setup n k)

def G (p : Phase) := B.U.stateAt (B.S.guidePoly n) p

def M (p : Phase) : Matrix (Ax n) (Slot k) ℂ :=
  Matrix.of fun a i => B.U.stateAt (B.S.columnPoly n i) p a

def position (p : Phase) (x : Slot k → ℂ) := B.G p + (B.M p).mulVec x

def thrust (p : Phase) (x : Slot k → ℂ) :=
  B.U.forceAt (B.S.guidePoly n) p + ∑ i, x i * B.U.forceAt (B.S.columnPoly n i) p

def speed (p : Phase) (x : Slot k → ℂ) :=
  B.U.stateAt (angular (B.S.guidePoly n)) p +
    ∑ i, x i • B.U.stateAt (angular (B.S.columnPoly n i)) p

theorem G_move (p : Phase) (t : ℝ) :
    B.G (p.move t) = B.U.state (jets t (B.S.guide n p)) := by
  rw [G,Bank.at_move,Gain.wave_guide]

theorem M_move (p : Phase) (t : ℝ) (x : Slot k → ℂ) :
    (B.M (p.move t)).mulVec x = B.U.state (jets t (combine x (B.S.column n p))) := by
  rw [jets_combine,map_sum]
  funext a
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M,Matrix.of_apply,Bank.at_move,Gain.wave_column,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem pos_move (p : Phase) (t : ℝ) (x : Slot k → ℂ) :
    B.position (p.move t) x = B.U.state (jets t (B.S.pulse n p x)) := by
  rw [position,B.G_move,B.M_move,Gain.pulse,jets_add,map_add]

theorem thrust_move (p : Phase) (t : ℝ) (x : Slot k → ℂ) :
    B.thrust (p.move t) x = B.U.force (jets t (B.S.pulse n p x)) := by
  simp only [thrust,Bank.forceAt,Bank.eval_force,Gain.pulse,jets_add,map_add,
    jets_combine,map_sum,map_smul,smul_eq_mul,Gain.wave_guide,Gain.wave_column]

theorem speed_move (p : Phase) (t : ℝ) (x : Slot k → ℂ) :
    B.speed (p.move t) x = B.U.state (jets t (D (B.S.pulse n p x))) := by
  simp only [speed,Bank.at_move,← D_wave,Gain.wave_guide,Gain.wave_column,
    Gain.pulse,combine,map_add,jets_add,map_sum,map_smul]
  congr 1
  rw [show ∑ i, x i • D (B.S.column n p i) = combine x (fun i => D (B.S.column n p i)) from rfl,
    jets_combine,map_sum]
  simp only [map_smul]

theorem independent (p : Phase) (hp : p.circle) (hw : p true ≠ 0)
    (x : Slot k → ℂ) (a : ℂ) (h : (B.M p).mulVec x = a • pin) : x = 0 := by
  refine B.S.rank B.U B.big hp (t := 0) (by simpa) x (a := a) ?_
  have b := B.M_move p 0 x
  rw [Phase.start,h,jets_combine,map_sum] at b
  simpa only [map_smul] using b.symm

theorem injective (p : Phase) (hp : p.circle) (hw : p true ≠ 0) :
    Function.Injective (B.M p).mulVec := by
  intro x y h
  apply sub_eq_zero.mp
  exact B.independent _ hp hw _ 0 (by rw [Matrix.mulVec_sub,h,sub_self,zero_smul])

end Setup
end SwitchingUES.Waves
