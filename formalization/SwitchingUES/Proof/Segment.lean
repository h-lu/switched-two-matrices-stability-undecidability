module

public import SwitchingUES.Proof.Motions

/-! Finite reindexing and a measurable selector for an arbitrary two-endpoint pencil, also when the endpoints coincide. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Pencil
open Scheme
open scoped Classical

variable (A : FieldOp I)

def mat (v : ℝ) : Mat (Fintype.card I) ℝ :=
  Matrix.of fun i j => A v (pin ((num I).symm j)) ((num I).symm i)

def segment : Family 2 (Fintype.card I) :=
  fun i => if i = 0 then mat A 0 else mat A (1/2)

theorem entry (v : ℝ) (i j : I) :
    mat A v (num I i) (num I j) = A v (pin j) i := by simp [mat]

variable {A} (h : Pencil A)
include h

theorem action (v : ℝ) (x : State (Fintype.card I)) (i : I) :
    (mat A v).mulVec x (num I i) = A v (x ∘ num I) i := by
  change (∑ j, mat A v (num I i) j * x j) = _
  rw [← (num I).sum_comp]
  simp only [entry]
  exact ((h i).on_basis _ _).symm

theorem interp (v : ℝ) :
    mat A v = (1-2*v) • mat A 0 + (2*v) • mat A (1/2) := by
  ext i j
  exact (h _).interp _ _

theorem hull_eq :
    convexHull ℝ (range (segment A)) = mat A '' Icc (0:ℝ) (1/2) := by
  have e : range (segment A) = {mat A 0,mat A (1/2)} := by
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [segment]
    · rintro (h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,by simpa [segment] using (Set.mem_singleton_iff.mp h).symm⟩
  rw [e,convexHull_pair,segment_eq_image]
  ext M
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r/2,⟨by linarith [hr.1],by linarith [hr.2]⟩,
      by rw [h.interp,show 2*(r/2)=r by ring]⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨2*r,⟨by linarith [hr.1],by linarith [hr.2]⟩,(h.interp _).symm⟩

theorem hull {v : Law} (hv : Control v) : Hull (segment A) (mat A ∘ v) := by
  have hc : Continuous (mat A) := by
    rw [show mat A = _ from funext h.interp]
    fun_prop
  exact ⟨hc.measurable.comp_aemeasurable hv.1,
    hv.2.mono fun t ht => by rw [h.hull_eq]; exact ⟨_,ht,rfl⟩⟩

theorem selector {B} (hb : Hull (segment A) B) :
    ∃ v, Control v ∧ B =ᵐ[time] mat A ∘ v := by
  have hB : ∀ᵐ t ∂time, B t ∈ mat A '' Icc (0:ℝ) (1/2) := h.hull_eq ▸ hb.2
  by_cases e : mat A (1/2) = mat A 0
  · refine ⟨fun _ => 0,⟨aemeasurable_const,.of_forall fun _ => ⟨le_rfl,by norm_num⟩⟩,?_⟩
    filter_upwards [hB] with t ht
    obtain ⟨r,_,er⟩ := ht
    rw [← er,h.interp,e,← add_smul,sub_add_cancel,one_smul]; rfl
  have hne : ∃ i j, mat A (1/2) i j ≠ mat A 0 i j := by
    by_contra! hx
    exact e (Matrix.ext hx)
  obtain ⟨i,j,hij⟩ := hne
  let read (M : Mat (Fintype.card I) ℝ) :=
    (M i j - mat A 0 i j) / (2 * (mat A (1/2) i j - mat A 0 i j))
  have hc : Continuous read :=
    ((continuous_id.matrix_elem i j).sub continuous_const).div_const _
  have key (r : ℝ) : read (mat A r) = r := by
    unfold read
    have hp := sub_ne_zero.mpr hij
    rw [h.interp r, Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      div_eq_iff (mul_ne_zero (by norm_num) hp)]
    ring
  have he : ∀ᵐ t ∂time, read (B t) ∈ Icc (0 : ℝ) (1/2) ∧ B t = mat A (read (B t)) := by
    filter_upwards [hB] with t ht
    obtain ⟨r,hr,er⟩ := ht
    rw [← er,key]
    exact ⟨hr,rfl⟩
  exact ⟨_,⟨hc.measurable.comp_aemeasurable hb.1,he.mono fun _ e => e.1⟩,he.mono fun _ e => e.2⟩

end Pencil
end SwitchingUES.Pencils
