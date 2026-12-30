module

public import SwitchingUES.Proof.Scheme

/-! Reading the scalar input from the one varying entry works directly on a.e. periodic hull laws. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

def Control (v : Law) :=
  AEMeasurable v time ∧ ∀ᵐ t ∂time, v t ∈ Icc (0 : ℝ) (1/2)

def Repeats (v : Law) := ∃ p : ℝ, 0 < p ∧ ∀ᵐ t ∂time, v (t+p) = v t

theorem line_segment (L : Line) (s : ℝ) :
    convexHull ℝ (range (L.pair s)) =
      (fun θ : ℝ => (1-θ) • L.pair s 0 + θ • L.pair s 1) '' Icc 0 1 := by
  have h : range (L.pair s) = {L.pair s 0,L.pair s 1} := by
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  rw [h,convexHull_pair,segment_eq_image]

namespace Scheme
variable (S : Scheme I) {s : ℝ}
    {B : ℝ → Mat (Fintype.card I) ℝ} {v : Law}

def read (s : ℝ) (M : Mat (Fintype.card I) ℝ) :=
  -M (num I S.row) (num I S.col) / (1+s)

theorem read_blend (hs : s ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    S.read s (S.blend s r) = r := by
  have hp : 1+s ≠ 0 := by linarith [hs.1]
  simp only [read,S.entry_blend,S.vacancy,and_self,ite_true,sub_eq_add_neg,zero_add,neg_neg]
  field_simp

theorem read_control (hs : s ∈ Icc (0 : ℝ) 1) (hb : Hull (S.line.pair s) B) :
    Control (S.read s ∘ B) ∧ B =ᵐ[time] S.blend s ∘ (S.read s ∘ B) := by
  have c : Continuous (S.read s) :=
    ((continuous_id.matrix_elem _ _).neg.div_const _)
  have h : ∀ᵐ t ∂time, S.read s (B t) ∈ Icc (0 : ℝ) (1/2) ∧
      B t = S.blend s (S.read s (B t)) := by
    filter_upwards [hb.2] with t ht
    erw [line_segment S.line s] at ht
    obtain ⟨r,hr,er⟩ := ht
    have he : B t = S.blend s (r / 2) := by
      rw [blend,show 2*(r/2)=r by ring]
      exact er.symm
    rw [he, S.read_blend hs]
    exact ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
  exact ⟨⟨c.measurable.comp_aemeasurable hb.1,h.mono fun _ p => p.1⟩,h.mono fun _ p => p.2⟩

theorem repeats_of_periodic (hp : Periodic B) (s : ℝ) : Repeats (S.read s ∘ B) := by
  obtain ⟨p,hp,he⟩ := hp
  exact ⟨p,hp,he.mono fun _ h => congrArg (S.read s) h⟩

theorem control_hull (s : ℝ) (hv : Control v) :
    Hull (S.line.pair s) (S.blend s ∘ v) := by
  have h : Continuous (S.blend s) := by unfold blend; fun_prop
  refine ⟨h.measurable.comp_aemeasurable hv.1,?_⟩
  filter_upwards [hv.2] with t ht
  erw [line_segment S.line s]
  exact ⟨2*v t,⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩

end Scheme
end SwitchingUES.Pencils
