module

public import SwitchingSupplement.Proof.Detached

/-! Joint continuity of the unlifted family in a rational scaling and an arbitrary real parameter. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Dynamics Pencils Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

variable (S : Detector p I J O) (e : Layout p I J O n)

omit [Fintype O] in
theorem cont_check (x : Vec (Space p I J)) (d : Out p J O) :
    Continuous fun r : ℚ => check S r d (warp S r x) := by
  rcases d with d|⟨l,d⟩
  · obtain ⟨a,ha⟩ := ratX S d
    simp only [check,Sum.elim_inl,ha,Function.comp_apply,warp]
    apply continuous_finsetSum
    intro i _
    split
    · exact continuous_const.mul (Rat.continuous_coe_real.mul continuous_const)
    exact continuous_const
  have eq (r : ℚ) : warp S r x ∘ block l = x ∘ block l := by
    ext; simp [warp,block,key,tx]
  simp only [check,Sum.elim_inr,eq]
  rcases d with _|_|_|_|_|_
  all_goals simp only [checkY,Sum.elim_inl,Sum.elim_inr]
  all_goals try exact continuous_const
  exact continuous_const.sub (continuous_const.add (Rat.continuous_coe_real.mul continuous_const))

omit [Fintype O] in
theorem cont_move (x : Vec (Space p I J)) (v : ℝ) (i : Space p I J) :
    Continuous fun z : ℚ × Point p => move S z.1 z.2 v x i := by
  rcases i with _|⟨l,_|_|_|_|b⟩
  all_goals simp only [move,Sum.elim_inl,Sum.elim_inr]
  all_goals try exact continuous_const
  cases b
  · simp only [Bool.false_eq_true,ite_false,κ]
    have a : Continuous fun z : ℚ × Point p => (z.1:ℝ) := Rat.continuous_coe_real.comp continuous_fst
    fun_prop
  simp only [ite_true]; exact continuous_const

theorem cont_full (x : Vec (All p I J O)) (v : ℝ) (i : All p I J O) :
    Continuous fun z : ℚ × Point p => damped (body S z.1 z.2) 0 v x i := by
  rcases i with i|_|_|⟨j,_|_⟩
  · apply (cont_move S (x ∘ orig) v i).sub
    unfold pull
    apply continuous_finsetSum
    exact fun o _ => ((cont_check S (pin i) o).comp continuous_fst).mul continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  rcases j with _|_|o
  all_goals simp only [damped,rotor,ite_true,row,Sum.elim_inr,Sum.elim_inl]
  · exact continuous_const
  · exact continuous_const
  exact (((cont_check S (x ∘ orig) o).comp continuous_fst).sub continuous_const).sub continuous_const

def raw (r : ℚ) (s : Point p) : Family 2 n := (pair S e 0 r).eval s

theorem continuous_pair (j : Fin 2) :
    Continuous fun z : ℚ × Point p => raw S e z.1 z.2 j := by
  simp_rw [raw,pair_eq]
  exact continuous_matrix fun i l => cont_full S (pin (e.symm l)) (ends j) (e.symm i)

end SwitchingUES.Supplement.Column
