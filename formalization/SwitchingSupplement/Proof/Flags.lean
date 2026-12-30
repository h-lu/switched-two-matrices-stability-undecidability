module

public import SwitchingSupplement.Proof.ReadLift

/-! The grid transition fixes the base coordinate and preserves the two clock parities for every measurable control. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical Interval

variable {n m : ℕ} {U : Bank n} {v : Law} {t : ℝ}

def mark (x : Vec (GridIx n)) : Vec (GridIx n) := fun i => (signs i:ℝ) * x i

theorem mark_grid (U : Bank n) (r : ℝ) (x : Vec (GridIx n)) :
    U.grid r (mark x) = mark (U.grid r x) := by
  funext i
  have e : (fun a => mark x (a,i.2)) = (signs i:ℝ) • (fun a => x (a,i.2)) := rfl
  change U.left r (fun a => mark x (a,i.2)) i.1 + tick r (fun b => mark x (i.1,b)) i.2 =
    (signs i : ℝ) * (U.left r (fun a => x (a,i.2)) i.1 + tick r (fun b => x (i.1,b)) i.2)
  rw [e,(U.left_aff i.1).scale,mul_add]
  rcases i with ⟨j,_|(_|_)⟩ <;> simp [tick,mark,signs]

theorem mark_motion {x : ℝ → Vec (GridIx n)} (h : Motion U.grid v x) :
    Motion U.grid v (fun t => mark (x t)) := by
  refine ⟨fun i => (h.ac i).scale _,?_⟩
  filter_upwards [h.der] with t ht
  rw [mark_grid]
  exact fun i => (ht i).const_mul _

theorem column (U : Bank n) (hv : Control v) (j : GridIx n) :
    Motion U.grid v (fun t => (Pencil.evolve U.grid v t).col j) := by
  simpa only [Matrix.mulVec_single_one] using U.grid_aff.solve hv (Pi.single j 1)

theorem entry_base (U : Bank n) (hv : Control v) (ht : 0 ≤ t) (j : GridIx n) :
    Pencil.evolve U.grid v t base j = if base = j then 1 else 0 := by
  have a := column U hv j
  obtain ⟨c,h⟩ := (a.ac base t ht).const_of_ae_hasDerivAt_zero (by
    rw [uIcc_of_le ht]
    filter_upwards [ae_time.mp a.der] with r hr
    intro h'
    have w := hr h'.1 base
    simpa [Bank.grid,kron,Bank.left,base,tick] using w)
  have e := (h t right_mem_uIcc).trans (h 0 left_mem_uIcc).symm
  simpa [U.grid_aff.start hv,Matrix.one_apply] using e

theorem change_base (U : Bank n) (hv : Control v) (ht : 0 ≤ t) :
    change (Pencil.evolve U.grid v t) (X base) = X base := by
  simp [change_X,entry_base U hv ht,apply_ite,ite_mul]

theorem entry_sign (U : Bank n) (hv : Control v) (ht : 0 ≤ t) (i j : GridIx n) :
    complexSigns signs i * (Pencil.evolve U.grid v t i j : ℂ) =
      complexSigns signs j * (Pencil.evolve U.grid v t i j : ℂ) := by
  have a := column U hv j
  have b := U.grid_aff.unique hv (mark_motion a) ht
  have c := U.grid_aff.unique hv (a.scale U.grid_aff (signs j:ℝ)) ht
  have e : mark ((Pencil.evolve U.grid v 0).col j) =
      (signs j:ℝ) • (Pencil.evolve U.grid v 0).col j := by
    funext k
    by_cases h : k = j <;> simp [mark,U.grid_aff.start hv,h]
  rw [e,← c] at b
  have u := congrFun b i
  unfold complexSigns
  simp only [mark,Matrix.col_apply,Pi.smul_apply,smul_eq_mul] at u
  exact_mod_cast u

theorem parity_move (U : Bank n) (hv : Control v) (ht : 0 ≤ t) (w : Tuple m (GridIx n))
    {L : Moment (GridIx n)} (h : Even (complexSigns signs) L) :
    parity (complexSigns signs) w * L (change (Pencil.evolve U.grid v t) (word w)) =
      L (change (Pencil.evolve U.grid v t) (word w)) := by
  rw [change_word,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : parity (complexSigns signs) w * (∏ i, (Pencil.evolve U.grid v t (w i) (a i):ℂ)) =
      parity (complexSigns signs) a * (∏ i, (Pencil.evolve U.grid v t (w i) (a i):ℂ)) := by
    rw [parity,parity,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => entry_sign U hv ht _ _
  rw [← mul_assoc,e,mul_comm (parity _ a),mul_assoc,h]

end SwitchingUES.Supplement.Lift
