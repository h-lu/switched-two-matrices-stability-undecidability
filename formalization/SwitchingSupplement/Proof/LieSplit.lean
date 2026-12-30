module

public import SwitchingSupplement.Proof.LieRows

/-! Isolation of each coupling by applying polynomials in the squared commutator. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils
open Matrix (vecMulVec)
variable {V : Type} [Fintype V]

variable {L : Sub V} {D T : Sq V} {ι : Type}

theorem pick_aux {c : ι → ℝ} {Q : ι → Sq V} (hc : Function.Injective c)
    (d : D ∈ L) (h : ∀ i, ad D (ad D (Q i)) = c i • Q i) (j : ι)
    (s : Finset ι) (ne : j ∉ s) (w : ι → ℝ) (a : w j ≠ 0)
    (b : ∑ i ∈ insert j s, w i • Q i ∈ L) : Q j ∈ L := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.sum_insert (Finset.notMem_empty j),Finset.sum_empty,add_zero] at b
    exact cancel a b
  | @insert k s hk ih =>
    simp only [Finset.mem_insert,not_or] at ne
    let u (i) := w i * (c i - c k)
    refine ih ne.2 u (mul_ne_zero a (sub_ne_zero.mpr (hc.ne ne.1))) ?_
    have p := L.sub_mem (comm d (comm d b)) (L.smul_mem (c k) b)
    simp only [ad_sum,ad_smul,h,Finset.smul_sum,← Finset.sum_sub_distrib] at p
    have eq (i) : w i • (c i • Q i) - c k • (w i • Q i) = u i • Q i := by
      rw [smul_smul,smul_smul,← sub_smul,mul_comm (c k),← mul_sub]
    simp_rw [eq] at p
    rw [Finset.insert_comm,Finset.sum_insert (by simp [Ne.symm ne.1,hk]),
      show u k = 0 by simp [u],zero_smul,zero_add] at p
    exact p

theorem pick [Fintype ι] {c : ι → ℝ} {Q : ι → Sq V}
    (hc : Function.Injective c) (cn : ∀ i, c i ≠ 0)
    (d : D ∈ L) (h : ∀ i, ad D (ad D (Q i)) = c i • Q i)
    (b : ad D T = 0) (m : T + ∑ i, Q i ∈ L) (j : ι) : Q j ∈ L := by
  have p := comm d (comm d m)
  simp only [ad_add,b,zero_add,ad_sum,h] at p
  refine pick_aux hc d h j (Finset.univ.erase j) (Finset.notMem_erase _ _) c (cn j) ?_
  rw [Finset.insert_erase (Finset.mem_univ _)]
  exact p

end SwitchingUES.Supplement.Tag
