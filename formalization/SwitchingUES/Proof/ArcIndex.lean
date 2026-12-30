module

public import SwitchingUES.Proof.Orientation

/-! Index the half-turns from the first visible interval. The initial phase is kept in the half-open fundamental interval. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k}
    {x : PathP n} {v : Law} {z : Trace} {a t : ℝ}

def offset (a : ℝ) (i : ℕ) := a - i * Real.pi

theorem offset_succ (a : ℝ) (i : ℕ) : offset a (i+1) = offset a i - Real.pi := by
  unfold offset; push_cast; ring

theorem offset_lt (ha : a < Real.pi) (i : ℕ) : offset a i < Real.pi :=
  (sub_le_self a (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le)).trans_lt ha

theorem offset_neg (ha : a < Real.pi) (i : ℕ) : offset a (i+1) < 0 := by
  rw [offset_succ]; exact sub_neg.mpr (offset_lt ha i)

theorem angle_int (a : ℝ) (i : ℤ) :
    angle (a-i*Real.pi) = angle a ∨ angle (a-i*Real.pi) = -angle a := by
  rcases Int.even_or_odd i with e|e
  · left; funext b; cases b <;>
      simp [Real.cos_sub_int_mul_pi,Real.sin_sub_int_mul_pi,e.neg_one_zpow,
        -Complex.ofReal_cos,-Complex.ofReal_sin]
  · right; funext b; cases b <;>
      simp [Real.cos_sub_int_mul_pi,Real.sin_sub_int_mul_pi,e.neg_one_zpow,
        -Complex.ofReal_cos,-Complex.ofReal_sin]

theorem offset_angle (a : ℝ) (i : ℕ) :
    angle (offset a i) = angle a ∨ angle (offset a i) = -angle a := by
  simpa only [offset,Int.cast_natCast] using angle_int a i

theorem offset_time (a t : ℝ) (i : ℕ) :
    angle (offset a i + t) = angle (a+t) ∨ angle (offset a i + t) = -angle (a+t) := by
  rw [show offset a i + t = offset (a+t) i by unfold offset; ring]
  exact offset_angle _ _

def segment (t : ℝ) : ℕ := ⌊t / Real.pi⌋₊

theorem segment_iff (ht : 0 ≤ t) (i : ℕ) :
    segment t = i ↔ t - i * Real.pi ∈ Ico 0 Real.pi := by
  rw [segment,Nat.floor_eq_iff (div_nonneg ht Real.pi_pos.le),le_div_iff₀ Real.pi_pos,
    div_lt_iff₀ Real.pi_pos,mem_Ico]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem segment_mem (ht : 0 ≤ t) :
    t - (segment t:ℝ) * Real.pi ∈ Ico 0 Real.pi := (segment_iff ht _).mp rfl

theorem segment_of (ha : 0 ≤ a) (ht : 0 ≤ t) :
    offset a (segment (a+t)) + t ∈ Ico 0 Real.pi := by
  rw [show offset a (segment (a+t)) + t = a+t - segment (a+t) * Real.pi by unfold offset; ring]
  exact segment_mem (add_nonneg ha ht)

namespace Setup

theorem Run.normalize (h : B.Run E v a x z) : ∃ b ∈ Ico 0 Real.pi, B.Run E v b x z := by
  obtain ⟨i,hi⟩ := (existsUnique_sub_zsmul_mem_Ico Real.pi_pos a 0).exists
  rw [zsmul_eq_mul,zero_add] at hi
  exact ⟨_,hi,h.rephase (angle_int a i)⟩

theorem Run.row (h : B.Run E v a x z) (i : ℕ) :
    B.Run E v (offset a i) x z := h.rephase (offset_angle a i)

theorem Arc.link {c d : Data k} (h : B.Arc E x a c) (g : B.Arc E x (a-Real.pi) d)
    (ha : a < Real.pi) : group c true = group d false := by
  have ht := (sub_pos.mpr ha).le
  have e := h.state _ ht (by rw [add_sub_cancel]; exact right_mem_Icc.mpr Real.pi_pos.le)
  have f := g.state _ ht (by
    rw [show a-Real.pi+(Real.pi-a) = 0 by ring]; exact left_mem_Icc.mpr Real.pi_pos.le)
  rw [add_sub_cancel] at e
  rw [show a-Real.pi+(Real.pi-a) = 0 by ring] at f
  exact (B.join c d).mp (e.symm.trans f)

end Setup
end SwitchingUES.Waves
