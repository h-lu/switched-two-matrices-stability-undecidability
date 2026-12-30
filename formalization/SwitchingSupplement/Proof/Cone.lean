module

public import SwitchingSupplement.Proof.Barycenter

/-! A strictly Metzler realization at zero scaling on a rational quotient. Each column is obtained from a strictly positive convex combination. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Pencils PolyLyap
open scoped Classical
variable {n : ℕ} {k : Fin n} {A : Family 2 n} {L : Type}

def liftPoint (k : Fin n) (x : State n) : State n := fun i => if i = k then 1 else x i

theorem lifted_step (a : Splits k A) (t : ℝ) (j : Fin 2) (x : State n) :
    (step t (A j)).mulVec (liftPoint k x) =
      liftPoint k ((step t (clamp k A j)).mulVec x) := by
  have c : (A j).mulVec (liftPoint k x) = (A j).mulVec x := by
    ext i
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    by_cases u : l = k <;> simp [liftPoint,u,a.col]
  have b : (A j).mulVec x k = 0 := by simp [Matrix.mulVec,dotProduct,a.row]
  simp only [step,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,c,clamp,Matrix.sub_mulVec,
    diag_apply]
  ext i
  by_cases e : i = k <;> simp [liftPoint,e,b,pin]

theorem lifted_mode [Fintype L] [NeZero n] [Nonempty L] (a : Splits k A)
    (g : Gauge n) {t r : ℝ} (ht : 0 < t)
    (h : ∀ i x, g.val x ≤ 1 → g.val ((step t (clamp k A i)).mulVec x) ≤ r)
    (δ : ℚ) (d : 0 < (δ:ℝ)) (q : L → RationalPoint n)
    (u : ∀ i, g.val ((δ:ℝ) • pin i) ≤ 1) (v : ∀ l, g.val (toReal (q l)) ≤ 1)
    {θ : ℝ} (b : θ < 1) (p : 0 < θ)
    (m : ∀ y, g.val y ≤ r → ∃ l, ‖y - θ • toReal (q l)‖ < share θ n * (2*δ))
    (j : Fin 2) :
    ∃ Q : Matrix (Node n L) (Node n L) ℝ, (∀ i l, i ≠ l → 0 < Q i l) ∧
      proj k δ q * Q = A j * proj k δ q := by
  let P := proj k δ q
  have z (l : Node n L) : ∃ w : Vec (Node n L), (∀ i, 0 < w i) ∧
      P.mulVec w = (step t (A j)).mulVec (fun i => P i l) := by
    let y := (step t (clamp k A j)).mulVec (point δ q l)
    obtain ⟨f,e⟩ := m y (h _ _ (point_ball δ q u v l))
    rw [show (fun i => P i l) = liftPoint k (point δ q l) by rfl,lifted_step a]
    exact barycentric k δ q θ d b p y f e
  choose w hw ew using z
  let W := Matrix.of fun i l => w l i
  have eq : P * W = step t (A j) * P := Matrix.ext fun i l => congrFun (ew l) i
  refine ⟨t⁻¹ • (W-1),fun i l ne => ?_,?_⟩
  · rw [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply_ne ne,sub_zero]
    exact mul_pos (inv_pos.mpr ht) (hw l i)
  change P * _ = A j * P
  rw [Matrix.mul_smul,Matrix.mul_sub,eq,Matrix.mul_one,step,Matrix.add_mul,Matrix.one_mul,
    Matrix.smul_mul,add_sub_cancel_left,inv_smul_smul₀ ht.ne']

abbrev Rect (n l : ℕ) (R : Type) := Matrix (Fin n) (Fin l) R
def StrictMetzler {l : ℕ} (Q : Family 2 l) := ∀ j i u, i ≠ u → 0 < Q j i u

structure QuotientData {l : ℕ} (k : Fin n) (P : Rect n l ℝ) (R : Rect l n ℝ) : Prop where
  proj : RatEntries P
  right : RatEntries R
  row : ∀ j, P k j = 1
  inverse : P * R = 1

theorem at_limit [NeZero n] (a : Splits k A) :
    ∃ (l : ℕ) (_ : 0 < l) (P : Rect n l ℝ) (R : Rect l n ℝ) (Q : Family 2 l),
      QuotientData k P R ∧ StrictMetzler Q ∧ ∀ j, P * Q j = A j * P := by
  obtain ⟨g,t,r,ht,r0,r1,h⟩ := inward a.stable
  obtain ⟨δ,d,u⟩ := radius g
  obtain ⟨θ,rθ,b⟩ := exists_between r1
  have e : 0 < share θ n * (2*δ) := mul_pos (share_pos θ (NeZero.pos _) b) (by positivity)
  obtain ⟨F,f,v,m⟩ := net g r0 rθ e
  have : Nonempty (↥F) := f.to_subtype
  let q (l : ↥F) := l.val
  have hm (y : State n) (hy : g.val y ≤ r) :
      ∃ l : ↥F, ‖y - θ • toReal (q l)‖ < share θ n * (2*δ) := by
    obtain ⟨l,hl,w⟩ := m y hy
    exact ⟨⟨l,hl⟩,w⟩
  choose Q hs eq using lifted_mode a g ht h δ d q (u := u)
    (fun l => v l.val l.property) b (r0.trans_lt rθ) hm
  let ι := Node n (↥F)
  let E := (Fintype.equivFin ι).symm
  let P := proj k δ q
  let R := sectionM (L := ↥F) k δ
  refine ⟨Fintype.card ι,Fintype.card_pos,P.submatrix id E,R.submatrix E id,
    fun j => (Q j).submatrix E E,⟨fun i j => rat_proj k δ q _ _,fun i j => rat_section k δ _ _,
      fun _ => proj_row k δ q _,?_⟩,fun j i l ne => hs j _ _ (E.injective.ne ne),fun j => ?_⟩
  · rw [Matrix.submatrix_mul_equiv,show P * R = 1 from right_inverse k δ q d]; rfl
  rw [Matrix.submatrix_mul_equiv,show P * Q j = _ from eq j,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

end SwitchingUES.Supplement.Positive
