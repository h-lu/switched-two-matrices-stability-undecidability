module

public import SwitchingUES.Proof.Pilots

/-! Assembly of a signal with its prescribed high-frequency pilots and all vertex data. First variations have the same band. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open LaurentPolynomial
variable {n k : ℕ} {p : Phase}

structure Gain where
  eps : ℚ
  eta : ℚ
  he : 0 < eps
  hb : 0 < eta

namespace Gain

variable (S : Gain)

def weight (i : Slot k) : ℚ := i.elim (2*S.eps) (fun _ => S.eps*S.eta)

def guide (n : ℕ) (p : Phase) : Series :=
  C (S.eps:ℂ) + ((S.eps*S.eta:ℚ):ℂ) • marker n (p.osc false) (p.osc true)

def column (n : ℕ) (p : Phase) (i : Slot k) := (S.weight i : ℂ) • clockRow n p i

def pulse (n : ℕ) (p : Phase) (x : Slot k → ℂ) :=
  S.guide n p + combine x (S.column n p)

def tangent (n : ℕ) (p : Phase) (x y : Slot k → ℂ) (a : ℂ) :=
  a • D (S.pulse n p x) + combine y (S.column n p)

theorem weight_pos (i : Slot k) : 0 < S.weight i := by
  cases i
  · exact mul_pos (by norm_num) S.he
  · exact mul_pos S.he S.hb

theorem low (hl : large n k) (x : Slot k → ℂ) (p : Phase) :
    Band (combine x (S.column n p)) (2*n+1) :=
  Band.combine _ _ fun i => (Band.raw hl p i).scale _

theorem mean (hp : p.circle) (x : Slot k → ℂ) (n : ℕ) :
    (combine x (S.column n p)).coeff 0 = 0 :=
  combine_mean _ _ fun i => by simp [column,raw_mean p hp]

theorem band (hl : large n k) (p : Phase) (x : Slot k → ℂ) :
    Band (S.pulse n p x) (bandSize n) := by
  have hb : 0 ≤ (bandSize n : ℤ) := by omega
  exact ((Band.const _).mono hb |>.add ((high_marker n p).scale _)).add
    ((S.low hl x p).mono (by unfold bandSize; omega))

def head (n : ℕ) := ((S.eps*S.eta:ℚ):ℂ) * firstPilot n
def second (n : ℕ) := ((S.eps*S.eta:ℚ):ℂ) * nextPilot n

theorem highest_coeff (hl : large n k) (x : Slot k → ℂ) (p : Phase)
    {j : ℤ} (hj : 2*n+1 < j) :
    (S.pulse n p x).coeff j = ((S.eps*S.eta:ℚ):ℂ) *
      (marker n (p.osc false) (p.osc true)).coeff j := by
  rw [pulse,guide, AddMonoidAlgebra.coeff_add,Finsupp.add_apply,(S.low hl x p).1 _ hj,
    add_zero,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C,
    ite_eq_right (by omega),zero_add,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]

theorem pilot (hl : large n k) (hp : p.circle) (x : Slot k → ℂ) :
    Pilot (bandSize n) (S.head n) (S.second n) S.eps p.chi (S.pulse n p x) := by
  have ne : ((S.eps*S.eta:ℚ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos S.he S.hb).ne'
  refine ⟨by unfold bandSize; omega, ⟨(n:ℤ)+3,by unfold bandSize; omega⟩,
    (S.band hl p x).1,mul_ne_zero ne (first_ne n),mul_ne_zero ne (next_ne n),hp.nz,?_,?_,?_⟩
  · rw [highest_coeff S hl x p (by unfold bandSize; omega),first_marker,head,mul_assoc]
  · rw [highest_coeff S hl x p (by unfold bandSize; omega),next_marker n hp,second,mul_assoc]
  rw [pulse,guide,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,S.mean hp,add_zero,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C,ite_eq_left rfl,
    AddMonoidAlgebra.coeff_smul_apply,marker,zero_mean,smul_zero,add_zero]

theorem tangent_band (hl : large n k) (p : Phase) (x y : Slot k → ℂ) (a : ℂ) :
    Band (S.tangent n p x y a) (bandSize n) :=
  ((S.band hl p x).deriv.scale _).add ((S.low hl y p).mono (by unfold bandSize; omega))

theorem tangent_coeff (hl : large n k) (p : Phase) (x y : Slot k → ℂ) (a : ℂ)
    {j : ℤ} (hj : 2*n+1 < j) :
    (S.tangent n p x y a).coeff j = (j:ℂ) * (a * Complex.I) * (S.pulse n p x).coeff j := by
  rw [tangent,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_D,(S.low hl y p).1 _ hj,freq]
  ring

theorem tangent_mean (hp : p.circle) (x y : Slot k → ℂ) (a : ℂ) (n : ℕ) :
    (S.tangent n p x y a).coeff 0 = 0 := by
  rw [tangent,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,coeff_D,S.mean hp,freq]
  simp

theorem rank (U : Bank n) (hl : large n k) (hp : p.circle)
    {t : ℝ} (ht : p.move t true ≠ 0) (x : Slot k → ℂ) {a : ℂ}
    (h : (∑ i, x i • U.state (jets t (S.column n p i))) = a • pin) : x = 0 := by
  have he := U.data_rank hl hp ht (fun i => x i * (S.weight i:ℂ)) (a := a) (by
    simpa only [column,jets_smul,map_smul,mul_smul] using h)
  funext i
  exact (mul_eq_zero.mp (congrFun he i)).resolve_right (by exact_mod_cast (S.weight_pos i).ne')

end Gain
end SwitchingUES.Waves
