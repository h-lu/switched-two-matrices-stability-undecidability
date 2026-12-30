module

public import SwitchingSupplement.Proof.Frame

/-! Strictly positive barycentric coordinates on the smaller ball by correcting each coordinate with a signed pair. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Pencils
open scoped Classical

variable {n : ℕ} {L : Type} [Fintype L] (k : Fin n) (δ : ℚ) (q : L → RationalPoint n)
  (θ : ℝ)

def share (r : ℕ) := (1-θ)/(4*r)

def mass (i : Fin n ⊕ L) := Sum.elim (fun _ => share θ n)
  (fun _ => share θ (Fintype.card L)) i

def error (δ : ℚ) (z : State n) (i : Fin n ⊕ L) :=
  Sum.elim (fun j => z j / (2*δ)) (fun _ => (0:ℝ)) i

def equalized (z : State n) (j : Node n L) :=
  if j.2 then mass θ j.1 + error δ z j.1 else mass θ j.1 - error δ z j.1

theorem share_pos {b : ℕ} (h : 0 < b) (t : θ < 1) : 0 < share θ b :=
  div_pos (sub_pos.mpr t) (by positivity)

theorem positive [NeZero n] [Nonempty L] {z : State n} (d : 0 < (δ:ℝ)) (t : θ < 1)
    (e : ‖z‖ < share θ n * (2*δ)) (j : Node n L) : 0 < equalized δ θ z j := by
  rcases j with ⟨i|u,b⟩
  · have h : |z i / (2*δ:ℝ)| < share θ n := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2 * δ by positivity),div_lt_iff₀ (by positivity),
        ← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans_lt e
    obtain ⟨a,b'⟩ := abs_lt.mp h
    cases b <;> simp only [equalized,mass,error,Sum.elim_inl,Bool.false_eq_true,ite_true,ite_false] <;>
      linarith
  cases b <;> simpa [equalized,mass,error] using
    share_pos θ (Fintype.card_pos (α := L)) t

theorem total [NeZero n] [Nonempty L] (z : State n) :
    ∑ j : Node n L, equalized δ θ z j = 1-θ := by
  rw [Fintype.sum_prod_type]
  have e (i : Fin n ⊕ L) : ∑ b, equalized δ θ z (i,b) = 2 * mass θ i := by
    simp only [Fintype.sum_bool,equalized,ite_true,Bool.false_eq_true,ite_false]
    ring
  simp only [e,Fintype.sum_sum_type,mass,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,share]
  have a : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have b : (Fintype.card L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp; ring

theorem corrected (z : State n) (d : 0 < (δ:ℝ)) (i : Fin n) :
    ∑ j : Node n L, point δ q j i * equalized δ θ z j = z i := by
  rw [Fintype.sum_prod_type]
  have e (l : Fin n ⊕ L) :
      ∑ b, point δ q (l,b) i * equalized δ θ z (l,b) =
        side δ q l i * (2*error δ z l) := by
    simp only [Fintype.sum_bool,equalized,point,ite_true,Bool.false_eq_true,ite_false,Pi.neg_apply]
    ring
  simp only [e,Fintype.sum_sum_type,error,side,Sum.elim_inl,Sum.elim_inr,mul_zero,
    Finset.sum_const_zero,add_zero,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [show pin i i = 1 by simp [pin],mul_one]
    field_simp
  · intro j _ ne; simp [pin,Ne.symm ne]
  simp

theorem average [NeZero n] [Nonempty L] (z : State n) (d : 0 < (δ:ℝ)) (i : Fin n) :
    (proj k δ q).mulVec (equalized δ θ z) i = if i = k then 1 - θ else z i := by
  by_cases h : i = k
  · simp only [Matrix.mulVec,dotProduct,proj,Matrix.of_apply,h,ite_true,one_mul,total]
  simp only [Matrix.mulVec,dotProduct,proj,Matrix.of_apply,ite_eq_right h,corrected _ _ _ _ d]

theorem barycentric [NeZero n] [Nonempty L] (d : 0 < (δ:ℝ)) (t : θ < 1) (p : 0 < θ)
    (y : State n) (l : L) (u : ‖y - θ • toReal (q l)‖ < share θ n * (2*δ)) :
    ∃ w : Vec (Node n L), (∀ j, 0 < w j) ∧
      (proj k δ q).mulVec w = fun i => if i = k then 1 else y i := by
  let z := y - θ • toReal (q l)
  let b : Node n L := (.inr l,true)
  refine ⟨equalized δ θ z + θ • pin b,fun j => add_pos_of_pos_of_nonneg
    (positive δ θ d t u j) (mul_nonneg p.le (by simp [pin]; split <;> norm_num)),?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_smul]
  ext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,average _ _ _ _ _ d]
  have c : (proj k δ q).mulVec (pin b) i = proj k δ q i b := proj_pin _ _ _ _ _
  rw [c]
  by_cases a : i = k
  · simp [proj,a]
  simp [proj,a,z,b,point,side]

end SwitchingUES.Supplement.Positive
