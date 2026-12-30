module

public import SwitchingSupplement.Proof.LieSpin

/-! Separating the hub and the output component with an extra plane, and transferring directed couplings along the hub. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

variable {t : Z O → ℝ} {L : Sub (Full I O)} {S : Body I O}

theorem blank_acts {j : Z O} (ne : j ≠ blank) :
    let B : Sq (Full I O) := W (f blank) hub
    ad B (ad B (attach S j)) = -((σ O:ℝ) • W (f j) hub) := by
  intro B
  have s : B.transpose = -B := J_skew _ _
  have u : B.mulVec (pin (f j)) = 0 := by simp [B,wedge,pin,f,hub,plane,Ne.symm ne]
  have v : B.mulVec (pin (g j)) = 0 := by simp [B,wedge,pin,f,g,hub,plane]
  have w : B.mulVec (pickup S j) = 0 := by
    rw [show B = W (f blank) hub by rfl,wedge,(pickup_off S j).1,(pickup_off S j).2.1]
    simp
  have h : B.mulVec (pin hub) = pin (f blank) := by
    rw [show B = W (f blank) hub by rfl,wedge]; simp [pin,hub,f,plane]
  have b : B.mulVec (pin (f blank)) = -pin hub := by
    rw [show B = W (f blank) hub by rfl,wedge]; simp [pin,f,plane,hub]
  simp only [attach,W,ad_add,ad_smul,ad_J s,u,v,w,h,b,zero_J,J_zero,add_zero,zero_add]
  simp [J,smul_sub]; abel

theorem get_f (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    W (f j) hub ∈ L := by
  have c := get_attach a d b blank
  have z : pickup S blank = 0 := rfl
  rw [attach,z,J_zero,add_zero] at c
  have r := cancel (pos O).ne' c
  by_cases ne : j = blank
  · exact ne.symm ▸ r
  have k := comm r (comm r (get_attach a d b j))
  rw [blank_acts ne] at k
  apply cancel (pos O).ne'
  exact L.toSubmodule.neg_mem_iff.mp k

theorem get_g (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    W (g j) hub ∈ L := by
  have k := comm d (get_f a d b j)
  rw [W,ad_J (spin_skew t),spin_f,spin_hub,J_mul,J_zero,add_zero] at k
  exact cancel (neg_ne_zero.mpr (a.positive j).ne') k

theorem get_signal (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    J (pin (g j)) (pickup S j) ∈ L := by
  have z := L.sub_mem (get_attach a d b j) (L.smul_mem (σ O:ℝ) (get_f a d b j))
  rwa [attach,add_sub_cancel_left] at z

theorem get_aux (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) :
    pin (g anchor) ∈ available L aux :=
  separate (get_drift a d b) (get_signal a d b anchor)
    (aux_zero S).1 (aux_zero S).2 (on_damped S ⟨_,rfl⟩).1 (on_damped S ⟨_,rfl⟩).2

theorem get_hub (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) :
    pin hub ∈ available L aux := by
  have k := carry_skew (get_g a d b anchor) (a := aux)
    (by simp [wedge,pin,hub,aux,g,plane]) (J_skew _ _) (get_aux a d b)
  rw [wedge,show pin (g anchor : Full I O) hub = 0 by simp [pin,g,plane,hub],
    show pin (g anchor : Full I O) (g anchor) = 1 by simp [pin],
    zero_smul,one_smul,zero_sub] at k
  exact (available L aux).neg_mem_iff.mp k

theorem via_hub {i : Full I O} (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L)
    (r : W i hub ∈ L) (h : i ≠ hub) (u : i ≠ aux) : pin i ∈ available L aux := by
  have k := carry_skew r (a := aux) (by rw [wedge,show pin (aux : Full I O) i = 0 by simp [pin,u]]; simp [pin,hub,aux])
    (J_skew _ _) (get_hub a d b)
  rw [wedge,show pin (hub : Full I O) i = 0 by simp [pin,h],
    show pin (hub : Full I O) hub = 1 by simp [pin],one_smul,zero_smul,sub_zero] at k
  exact k

theorem all_g (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    pin (g j) ∈ available L aux := via_hub a d b (get_g a d b j) (by simp [g,plane,hub])
      (by simp [g,plane,aux])

theorem all_f (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (j : Z O) :
    pin (f j) ∈ available L aux := via_hub a d b (get_f a d b j) (by simp [f,plane,hub])
      (by simp [f,plane,aux])

theorem get_outputs (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) (o : O) :
    embed (output S o) ∈ available L aux := by
  have h : pickup S (site o) = embed (output S o) := rfl
  have c : (J (pin (g (site o))) (pickup S (site o))).mulVec (pin aux) = 0 := by
    rw [action,dot_pin,dot_pin,h]
    simp [embed,pin,aux,g,plane]
  have k := carry_skew (get_signal a d b (site o)) c (J_skew _ _) (all_g a d b (site o))
  rw [action,dot_pin,dot_pin,(pickup_off _ _).2.2,zero_smul,
    show pin (g (site o) : Full I O) (g (site o)) = 1 by simp [pin],one_smul,zero_sub,h] at k
  exact (available L aux).neg_mem_iff.mp k

end SwitchingUES.Supplement.Tag
