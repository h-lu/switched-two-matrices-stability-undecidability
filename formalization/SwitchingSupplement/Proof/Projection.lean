module

public import SwitchingSupplement.Proof.Fabric
public import SwitchingSupplement.Proof.Arcs

/-! One single orthogonal projection gives the negative symmetric part, independent of both the parameter and the control. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Plane


open Pencils Dynamics Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

abbrev All (p : ℕ) (I O : Type) := Full I (Out p O)
abbrev Layout (p : ℕ) (I O : Type) (n : ℕ) := All p I O ≃ Fin n

def mask : Vec (Full I O) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

omit [Fintype I] [Fintype O] in
theorem mask_sq (i : Full I O) : mask i * mask i = mask i := by
  rcases i with _|_|_ <;> simp [mask]

omit [Fintype I] [Fintype O] in
theorem units : (weight (1 : Vec I) (1 : Vec O)) = 1 := by
  ext i
  rcases i with _|_|_|⟨_|_|_,_⟩ <;> rfl

theorem diag_loss (x : Vec (Full I O)) :
    (∑ i, mask i * x i ^ 2) = loss 1 x := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  rw [Fintype.sum_prod_type]
  have a (j : Z O) : mass 1 j = 1 := by rcases j with _|_|_ <;> rfl
  simp only [mask,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,one_mul,
    loss,a,sub_self,mul_zero,zero_add,add_zero,zero_mul,Fintype.sum_bool]
  refine congrArg (_ + ·) ?_
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem skew_of {M : Mat n ℝ} (h : ∀ x, ∑ i, x i * M.mulVec x i = 0) :
    M.transpose = -M := by
  have cross (x y : State n) :
      (∑ i, x i * M.mulVec y i) + (∑ i, y i * M.mulVec x i) = 0 := by
    have a := h (x+y)
    simp only [Matrix.mulVec_add,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,h,
      zero_add,add_zero] at a
    exact (add_comm _ _).trans a
  ext i j
  apply eq_neg_of_add_eq_zero_left
  simpa [Matrix.mulVec,dotProduct,pin,mul_ite,ite_mul] using cross (pin j) (pin i)

theorem sym_of {M : Mat n ℝ} (d : State n)
    (a : ∀ x, ∑ i, x i * M.mulVec x i = -(∑ i, d i * x i ^ 2)) :
    (2⁻¹:ℝ) • (M + M.transpose) = -Matrix.diagonal d := by
  have e : (M + Matrix.diagonal d).transpose = -(M + Matrix.diagonal d) := by
    apply skew_of
    intro x
    simp only [Matrix.add_mulVec,Pi.add_apply,mul_add,Finset.sum_add_distrib,
      Matrix.mulVec_diagonal,a]
    apply neg_add_eq_zero.mpr
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.transpose_add,Matrix.diagonal_transpose] at e
  ext i j
  have h := congrArg (fun A : Mat n ℝ => A i j) e
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul] at h ⊢
  linarith

variable (S : Detector p I J O) (e : Layout p I O n) (ω : Z (Out p O) → ℚ) (s t : Point p)

omit [Fintype I] [Fintype O] in
include e in
theorem order : 0 < n := Nat.zero_lt_of_lt (e aux).isLt

def pair : Pair p :=
  fabricate e (order e) ((plane_pattern S).tag ω)

theorem pair_eq :
    (pair S e ω).eval s = family e (fun s => damped (body S s) ω) s :=
  fabricated e _ _ s

theorem rep : Represents e ((pair S e ω).eval s) (damped (body S s) ω) :=
  table_rep e _ _ s

theorem value (i j : All p I O) :
    (pair S e ω).eval s 1 (e i) (e j) = damped (body S s) ω (1/2) (pin j) i := by
  rw [pair_eq,entry]; rfl

def diagonal : Mat n ℝ := Matrix.diagonal (mask ∘ e.symm)

omit [Fintype I] [Fintype O] in
theorem projector : (diagonal e).transpose = diagonal e ∧ diagonal e * diagonal e = diagonal e := by
  refine ⟨Matrix.diagonal_transpose _,?_⟩
  rw [diagonal,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mask_sq (e.symm i))

theorem symmetric (j : Fin 2) :
    (2⁻¹:ℝ) • ((pair S e ω).eval s j + ((pair S e ω).eval s j).transpose) = -diagonal e := by
  apply sym_of (n := n)
  intro x
  have b := (Tag.dissipation (balanced S s) (rep S e ω s)).identity j x
  simp only [Quad.dot,quad,units,Function.comp_apply,Pi.one_apply,one_mul,damage] at b
  refine b.trans ?_
  rw [← diag_loss]
  congr 1
  rw [← e.sum_comp (fun i => (mask ∘ e.symm) i * x i ^ 2)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

end SwitchingUES.Supplement.Plane
