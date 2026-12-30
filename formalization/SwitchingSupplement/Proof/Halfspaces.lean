module

public import SwitchingSupplement.Proof.FaceElim

/-! Finite affine inequalities from the actual vertices, over the given coefficient field. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Faces


variable {p k : ℕ} {P : Set (Point p)} {R : Type} [Field R] [Algebra R ℝ]

namespace Row

def weight (i : Fin k) : Row p k R := ⟨⟨0,fun _ => 0⟩,fun j => if j=i then 1 else 0⟩
def mass : Row p k R := ⟨⟨-1,fun _ => 0⟩,fun _ => 1⟩
def coord (v : Fin k → Fin p → R) (j : Fin p) : Row p k R :=
  ⟨⟨0,fun i => if i=j then -1 else 0⟩, fun i => v i j⟩
def opp (u : Row p k R) : Row p k R :=
  ⟨⟨-u.f.bias,fun i => -u.f.slope i⟩,fun i => -u.c i⟩

open Classical in
def system (v : Fin k → Fin p → R) : Finset (Row p k R) :=
  let E := insert mass (Finset.univ.image (coord v))
  Finset.univ.image weight ∪ (E ∪ E.image opp)

theorem val_opp (u : Row p k R) (s : Point p) (w : Fin k → ℝ) :
    u.opp.val s w = -u.val s w := by
  simp only [val,opp,Aff.eval,map_neg,neg_mul,Finset.sum_neg_distrib]
  ring

theorem val_coord (v : Fin k → Fin p → R) (s : Point p) (w : Fin k → ℝ)
    (j : Fin p) :
    (coord v j).val s w = -s j + ∑ i, w i * algebraMap R ℝ (v i j) := by
  simp [coord,val,Aff.eval,apply_ite (algebraMap R ℝ),mul_comm]

theorem system_iff (v : Fin k → Fin p → R) (s : Point p) (w : Fin k → ℝ) :
    (∀ u ∈ system v, 0 ≤ u.val s w) ↔
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • (fun j => algebraMap R ℝ (v i j)) = s := by
  classical
  have hw (i : Fin k) : (weight i : Row p k R).val s w = w i := by
    simp [val,weight,Aff.eval,apply_ite (algebraMap R ℝ),ite_mul]
  have hm : (mass : Row p k R).val s w = -1 + ∑ i, w i := by
    simp [val,mass,Aff.eval]
  simp only [system,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_univ,true_implies,
    Finset.forall_mem_insert,val_opp,val_coord,hw,hm,neg_nonneg]
  constructor
  · rintro ⟨h,⟨a,b⟩,c,d⟩
    refine ⟨h,by linarith,?_⟩
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    linarith [@b j,@d j]
  rintro ⟨h,e,f⟩
  have g (j : Fin p) : ∑ i, w i * algebraMap R ℝ (v i j) = s j := by
    simpa [Finset.sum_apply] using congrFun f j
  simp [h,e,g]

end Row

def Describes (P : Set (Point p)) (J : Finset (Aff p R)) : Prop :=
  ∀ s, s ∈ P ↔ ∀ f ∈ J, 0 ≤ f.eval s

theorem describe (hP : Polytope P)
    (hr : ∀ s ∈ P.extremePoints ℝ, ∀ i, ∃ a : R, s i = algebraMap R ℝ a) :
    ∃ J : Finset (Aff p R), Describes P J := by
  obtain ⟨k,v,hv⟩ := hP.vertices
  choose u hu using fun j => hr (v j) (hv ▸ mem_range_self j)
  have e : v = fun j i => algebraMap R ℝ (u j i) := funext fun j => funext (hu j)
  obtain ⟨J,hJ⟩ := Row.eliminate (Row.system u)
  refine ⟨J,fun s => ?_⟩
  rw [← hJ,← hP.hull,← hv,barycentric,e]
  simp only [Row.system_iff]

theorem describe_real (hP : Polytope P) :
    ∃ J : Finset (Aff p ℝ), Describes P J :=
  describe hP fun s _ i => ⟨s i,rfl⟩

theorem describe_rat (hP : Polytope P) (hR : RationalPolytope P) :
    ∃ J : Finset (Aff p ℚ), Describes P J := by
  apply describe hP
  intro s hs i
  obtain ⟨a,ha⟩ := hR s hs i
  exact ⟨a,by simpa using ha⟩

end SwitchingUES.Supplement.Faces
