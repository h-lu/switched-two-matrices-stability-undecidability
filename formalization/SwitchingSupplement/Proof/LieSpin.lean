module

public import SwitchingSupplement.Proof.Drift

/-! The pure rotation limit, its squared commutator eigenvalues, and spectral separation of the planes. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

def spin (I : Type) (t : Z O → ℝ) : Sq (Full I O) :=
  ∑ j, t j • W (f j) (g j)

variable (S : Body I O) (t : Z O → ℝ)
omit [Fintype I] in
theorem spin_skew : (spin I t).transpose = -spin I t := by
  simp only [spin,W,Matrix.transpose_sum,Matrix.transpose_smul,J_skew,smul_neg,Finset.sum_neg_distrib]

theorem spin_silent {x : Vec (Full I O)} (h : off x) : (spin I t).mulVec x = 0 := by
  simp only [spin,Matrix.sum_mulVec,Matrix.smul_mulVec,wedge,h.2.1,h.2.2,zero_smul,
    sub_zero,smul_zero,Finset.sum_const_zero]

theorem spin_hub : (spin I t).mulVec (pin hub) = 0 := by
  simp only [spin,Matrix.sum_mulVec,Matrix.smul_mulVec,wedge]
  simp [pin,hub,f,g,plane]

theorem spin_f (j : Z O) : (spin I t).mulVec (pin (f j)) = (-t j) • pin (g j) := by
  simp only [spin,Matrix.sum_mulVec,Matrix.smul_mulVec,wedge]
  have a (i : Z O) : pin (f j : Full I O) (g i) = 0 := by simp [pin,f,g,plane]
  have b (i : Z O) : pin (f j : Full I O) (f i) = if i = j then 1 else 0 := by
    simp [pin,f,plane]
  simp [a,b,ite_smul,smul_ite,Finset.sum_neg_distrib]

theorem spin_g (j : Z O) : (spin I t).mulVec (pin (g j)) = (t j) • pin (f j) := by
  simp only [spin,Matrix.sum_mulVec,Matrix.smul_mulVec,wedge]
  have a (i : Z O) : pin (g j : Full I O) (f i) = 0 := by simp [pin,f,g,plane]
  have b (i : Z O) : pin (g j : Full I O) (g i) = if i = j then 1 else 0 := by
    simp [pin,g,plane]
  simp [a,b,ite_smul,smul_ite]

theorem drift_comm : ad (spin I t) (drift S) = 0 := by
  have c (j : Z O) : ad (drift S) (W (f j) (g j)) = 0 := by
    have u := on_damped S (i := f j) ⟨_,rfl⟩
    have v := on_damped S (i := g j) ⟨_,rfl⟩
    rw [W,J,ad_sub,ad_outer,ad_outer,u.1,u.2,v.1,v.2]
    simp
  have z : ad (drift S) (spin I t) = 0 := by
    simp only [spin,ad_sum,ad_smul,c,smul_zero,Finset.sum_const_zero]
  exact sub_eq_zero.mpr (sub_eq_zero.mp z).symm

theorem spin_attach (j : Z O) :
    ad (spin I t) (ad (spin I t) (attach S j)) = (-(t j)^2) • attach S j := by
  simp only [attach,W,ad_add,ad_smul,ad_J (spin_skew t),spin_f,spin_g,spin_hub,
    spin_silent t (pickup_off S j),J_zero,add_zero,J_mul]
  rw [smul_add,smul_comm (σ O:ℝ)]
  simp only [smul_smul]
  ring_nf

structure Tunes (t : Z O → ℝ) : Prop where
  positive : ∀ j, 0 < t j
  diff : Function.Injective t

variable {t} {L : Sub (Full I O)} {S}

theorem get_attach (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    attach S j ∈ L := by
  refine pick (c := fun k => -(t k)^2) ?_ ?_ d (spin_attach S t) (drift_comm S t) b j
  · intro k l e
    exact a.diff (by nlinarith [a.positive k,a.positive l])
  intro i; exact neg_ne_zero.mpr (pow_ne_zero 2 (a.positive i).ne')

theorem get_drift (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) :
    drift S ∈ L := by
  have z : ∑ j, attach S j ∈ L := L.toSubmodule.sum_mem fun j _ => get_attach a d b j
  simpa only [base,add_sub_cancel_right] using L.sub_mem b z

end SwitchingUES.Supplement.Tag
