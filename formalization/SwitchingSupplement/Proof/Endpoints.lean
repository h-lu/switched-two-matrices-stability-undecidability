module

public import SwitchingSupplement.Proof.ReadRows

/-! A common interface for arbitrary finite numberings, two endpoints, and measurable hull laws. The scalar control is in [0,1/2]. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Dynamics


open Pencils

variable {I : Type} {n : ℕ} {A : Family 2 n} {v : Law}
  {B : ℝ → Mat n ℝ} {e : I ≃ Fin n} {D : FieldOp I}

def mix (A : Family 2 n) (r : ℝ) := (1-2*r) • A 0 + (2*r) • A 1

theorem convex (A : Family 2 n) :
    convexHull ℝ (range A) = mix A '' Icc (0:ℝ) (1/2) := by
  have e : range A = {A 0,A 1} := by
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    rintro (h|h)
    · exact ⟨0,h.symm⟩
    exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  rw [e,convexHull_pair,segment_eq_image]
  ext M
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r/2,⟨by linarith [hr.1],by linarith [hr.2]⟩,
      by rw [mix,show 2*(r/2)=r by ring]⟩
  rintro ⟨r,hr,rfl⟩
  exact ⟨2*r,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩

theorem hull (A : Family 2 n) (h : Control v) : Hull A (mix A ∘ v) :=
  ⟨(show Continuous (mix A) by unfold mix; fun_prop).measurable.comp_aemeasurable h.1,
    h.2.mono fun _ ht => by rw [convex]; exact ⟨_,ht,rfl⟩⟩

theorem selector (h : Hull A B) :
    ∃ v, Control v ∧ B =ᵐ[time] mix A ∘ v ∧ (Periodic B → Repeats v) := by
  have a : ∀ᵐ t ∂time, B t ∈ mix A '' Icc (0:ℝ) (1/2) := convex A ▸ h.2
  by_cases b : A 1 = A 0
  · refine ⟨fun _ => 0,⟨aemeasurable_const,.of_forall fun _ => ⟨le_rfl,by norm_num⟩⟩,?_,
      fun _ => ⟨1,one_pos,.of_forall fun _ => rfl⟩⟩
    filter_upwards [a] with t ht
    obtain ⟨r,_,e⟩ := ht
    simp [← e,mix,b,← add_smul]
  have u : ∃ i j, A 1 i j ≠ A 0 i j := by
    by_contra! hu
    exact b (Matrix.ext hu)
  obtain ⟨i,j,ne⟩ := u
  let f (M : Mat n ℝ) := (M i j - A 0 i j) / (2 * (A 1 i j - A 0 i j))
  have c : Continuous f := ((continuous_id.matrix_elem i j).sub continuous_const).div_const _
  have key (r : ℝ) : f (mix A r) = r := by
    unfold f mix
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne))]
    ring
  have g : ∀ᵐ t ∂time, f (B t) ∈ Icc (0:ℝ) (1/2) ∧ B t = mix A (f (B t)) := by
    filter_upwards [a] with t ht
    obtain ⟨r,hr,e⟩ := ht
    rw [← e,key]
    exact ⟨hr,rfl⟩
  refine ⟨_,⟨c.measurable.comp_aemeasurable h.1,g.mono fun _ x => x.1⟩,g.mono fun _ x => x.2,?_⟩
  rintro ⟨p,hp,he⟩
  exact ⟨p,hp,he.mono fun _ ht => congrArg f ht⟩

def Represents (e : I ≃ Fin n) (A : Family 2 n) (D : FieldOp I) :=
  ∀ r x, (mix A r).mulVec x ∘ e = D r (x ∘ e)

theorem Represents.motion (h : Represents e A D) (a : B =ᵐ[time] mix A ∘ v)
    {x : ℝ → State n} (hx : Solves B x) : Motion D v (fun t => x t ∘ e) := by
  refine ⟨fun i T ht => index_ac (hx.1 T ht) (e i),?_⟩
  filter_upwards [hx.2,a] with t ht ha
  rw [ha] at ht
  rw [← h]
  exact fun i => index_derivative ht (e i)

theorem Represents.solves (h : Represents e A D) {x : ℝ → Vec I}
    (hx : Motion D v x) : Solves (mix A ∘ v) (fun t => x t ∘ e.symm) := by
  have r : Regular (fun t => x t ∘ e.symm) := fun _ => hx.ac _
  refine ⟨r.ac,?_⟩
  filter_upwards [hx.der] with t ht
  apply DAt.deriv
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  have g := congrFun (h (v t) (x t ∘ e.symm)) i
  simpa [Function.comp_def] using ((show HasDerivAt (fun r => x r i)
    (((mix A (v t)).mulVec (x t ∘ e.symm) ∘ e) i) t by rw [g]; simpa [Function.comp_def] using ht i))

variable [Fintype I] (e D)
def matrix (r : ℝ) : Mat n ℝ :=
  Matrix.of fun i j => D r (pin (e.symm j)) (e.symm i)

theorem action (hd : Pencil D) (r : ℝ) (x : State n) :
    (matrix e D r).mulVec x ∘ e = D r (x ∘ e) := by
  funext i
  change (∑ j, matrix e D r (e i) j * x j) = _
  rw [← e.sum_comp]
  simp only [matrix,Matrix.of_apply,Equiv.symm_apply_apply]
  exact ((hd _).on_basis _ _).symm

def ends (i : Fin 2) : ℝ := if i = 0 then 0 else 1/2

theorem by_matrix (hd : Pencil D) : Represents e (fun i => matrix e D (ends i)) D := by
  intro v x
  have g : mix (fun i => matrix e D (ends i)) v = matrix e D v := by
    ext i j
    exact ((hd _).interp v _).symm
  rw [g,action e D hd]

-- Share the generated equations across downstream imports.
attribute [local simp] ends.eq_1

end SwitchingUES.Supplement.Dynamics
