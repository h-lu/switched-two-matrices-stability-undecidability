module

public import SwitchingUES.Proof.Outputs

/-! Project to the three scalar tensor motions. The remaining free coordinates vanish if all three projections vanish. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Scalar

variable {S : Scalar I J D} {v : Law} {s ρ : ℝ}
    {x : ℝ → Vec (Space I J)} {T : ℝ → Vec I}

structure Solution (S : Scalar I J D) (s : ℝ) (v : Law) (x : ℝ → Vec (Space I J)) : Prop where
  motion : Motion (S.free.act s) v x
  rows : ∀ t, 0 ≤ t → S.Rows (x t)
  ne : x 0 ≠ 0

theorem free_iff (S : Scalar I J D) (s : ℝ) (v : Law) :
    S.core.Free s v ↔ ∃ x, S.Solution s v x := by
  constructor
  · rintro ⟨x,h,hn,hc⟩
    exact ⟨x,h,fun t ht => (S.rows _).mp (hc t ht),hn⟩
  · rintro ⟨x,h⟩
    exact ⟨x,h.motion,h.ne,fun t ht => (S.rows _).mpr (h.rows t ht)⟩

theorem Rows.zero {z : Vec (Space I J)} (h : S.Rows z)
    (hx : z ∘ tx = 0) (hy : z ∘ ty = 0) (hh : z ∘ th = 0) : z = 0 := by
  funext k
  rcases k with (i|j|⟨⟩)|i|i|j|⟨⟩|b
  · exact congrFun hx i
  · change z (px j) = 0
    rw [h.eqPX,hx]
    rw [show S.P 0 j = 0 from (S.ratP j).at_zero,zero_add]
    exact (S.ratE j).at_zero
  · change z zx = 0
    rw [h.eqZX,hx,S.ratZ.at_zero]
  · exact congrFun hy i
  · exact congrFun hh i
  · change z (py j) = 0
    rw [h.eqPY,hy,hh,show S.E 0 j = 0 from (S.ratE j).at_zero,
      show S.P 0 j = 0 from (S.ratP j).at_zero,sub_zero]
  · change z zy = 0
    rw [h.eqZY,hh,S.ratZ.at_zero,neg_zero]
  · change z (rr b) = 0
    rw [h.eqR,hy]
    exact (S.ratR b).at_zero

namespace Solution
variable (h : S.Solution s v x)
include h

theorem Xquiet : S.Quiet v (fun t => x t ∘ tx) := by
  refine ⟨⟨fun i => h.motion.ac _,?_⟩,fun t ht => (h.rows t ht).quietX⟩
  filter_upwards [h.motion.der] with t ht
  intro i
  have e := ht (tx i)
  rw [act_tx] at e
  exact e

theorem Yquiet : S.Quiet v (fun t => x t ∘ ty) := by
  refine ⟨⟨fun i => h.motion.ac _,?_⟩,fun t ht => (h.rows t ht).quietY⟩
  filter_upwards [h.motion.der] with t ht
  intro i
  have e := ht (ty i)
  rw [act_ty] at e
  exact e

theorem Hquiet : S.Quiet v (fun t => x t ∘ th) := by
  refine ⟨⟨fun i => h.motion.ac _,?_⟩,fun t ht => (h.rows t ht).quietH⟩
  filter_upwards [h.motion.der] with t ht
  intro i
  have e := ht (th i)
  rw [act_th] at e
  exact e

theorem quiet : ∃ y, S.Quiet v y ∧ y 0 ≠ 0 := by
  by_contra! hb
  exact h.ne ((h.rows 0 le_rfl).zero (hb _ h.Xquiet) (hb _ h.Yquiet) (hb _ h.Hquiet))

end Solution

end Scalar

theorem Form.plus {f : Vec I → ℝ} (h : Form f) (x y : Vec I) :
    f (x+y) = f x + f y := by
  obtain ⟨a,h⟩ := h
  simp [h,mul_add,Finset.sum_add_distrib]

theorem Form.minus {f : Vec I → ℝ} (h : Form f) (x y : Vec I) :
    f (x-y) = f x - f y := by
  obtain ⟨a,h⟩ := h
  simp [h,mul_sub,Finset.sum_sub_distrib]

end SwitchingUES.Pencils
