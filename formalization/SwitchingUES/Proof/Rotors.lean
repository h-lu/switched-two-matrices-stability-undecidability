module

public import SwitchingUES.Proof.Spectrum

/-! A rational skew bank of distinct plane rotations, above the signal band. Its transfer vectors have strictly ordered bilinear squares. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

abbrev Ax (n : ℕ) := Fin n × Bool

structure Bank (n : ℕ) where
  N : ℕ
  w : Fin n → ℕ
  high : ∀ a, N < w a
  inj : Function.Injective w
  even : ∀ a, Even (w a)
  base : Fin n

variable {n : ℕ}

namespace Bank
variable (U : Bank n)

def chain : Chain (Ax n) where
  A x i := if i.2 then (U.w i.1 : ℝ) * x (i.1,false) else -((U.w i.1 : ℝ) * x (i.1,true))
  b i := if i.2 then 0 else 1
  L := U.w U.base
  ratA := by
    rintro ⟨i,_|_⟩
    · simpa using (Form.mul (U.w i : ℚ) (Form.get (I := Ax n) (i,true))).neg
    · simpa using Form.mul (U.w i : ℚ) (Form.get (I := Ax n) (i,false))
  skew := by
    intro x
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => by simp; ring

theorem wpos (a) : 0 < U.w a := lt_of_le_of_lt (Nat.zero_le _) (U.high a)
theorem cw (a) : (U.w a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (U.wpos a).ne'

def gap (a : Fin n) (j : ℤ) : ℝ := (U.w a : ℝ)^2 - (j:ℝ)^2

theorem gap_pos (a) {j : ℤ} (hj : |j| ≤ (U.N : ℤ)) : 0 < U.gap a j := by
  have he : |(j:ℝ)| < (U.w a : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast lt_of_le_of_lt hj (Int.ofNat_lt.mpr (U.high a))
  rw [gap,sub_pos,← sq_abs (j:ℝ)]
  gcongr

theorem gap_anti (a) {i j : ℤ} (h : |i| < |j|) : U.gap a j < U.gap a i := by
  have he : |(i:ℝ)| < |(j:ℝ)| := by exact_mod_cast h
  unfold gap
  rw [← sq_abs (i:ℝ),← sq_abs (j:ℝ)]
  gcongr

def slope (j : ℤ) : ℝ := ∑ a, (U.gap a j)⁻¹

theorem slope_pos {j : ℤ} (hj : |j| ≤ (U.N : ℤ)) : 0 < U.slope j :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (U.gap_pos i hj)) ⟨U.base,Finset.mem_univ _⟩

theorem slope_mono {i j : ℤ} (hj : |j| ≤ (U.N : ℤ)) (h : |i| < |j|) :
    U.slope i < U.slope j :=
  Finset.sum_lt_sum_of_nonempty ⟨U.base,Finset.mem_univ _⟩
    (fun a _ => by simpa [one_div] using
      one_div_lt_one_div_of_lt (U.gap_pos a hj) (U.gap_anti a h))

def W (a : Ax n) (j : ℤ) : ℂ :=
  (if a.2 then (U.w a.1 : ℂ) else freq j) / (U.gap a.1 j : ℂ)

theorem W_conj (a : Ax n) (j : ℤ) : conj (U.W a (-j)) = U.W a j := by
  rcases a with ⟨a,_|_⟩ <;> simp [W,freq,gap]

theorem W_sq (a : Fin n) (j : ℤ) :
    U.W (a,true) j * U.W (a,true) j + U.W (a,false) j * U.W (a,false) j =
      (U.gap a j : ℂ)⁻¹ := by
  have eq : (U.w a : ℂ) * (U.w a : ℂ) + freq j * freq j = (U.gap a j : ℂ) := by
    rw [freq,mul_mul_mul_comm (j:ℂ) Complex.I (j:ℂ),Complex.I_mul_I,gap]
    push_cast; ring
  simp only [W,ite_true,Bool.false_eq_true,ite_false]
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,eq]
  by_cases h : (U.gap a j : ℂ) = 0
  · simp [h]
  field_simp

def response : Response (Ax n) where
  N := U.N
  W := U.W
  real := U.W_conj
  B := U.slope
  diagonal := by
    intro j
    rw [Fintype.sum_prod_type,slope,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, U.W_sq,Complex.ofReal_inv]
  positive := fun _ h => U.slope_pos h
  unique := by
    intro i j hi hj e
    exact le_antisymm (le_of_not_gt fun h => (U.slope_mono hi h).ne e.symm)
      (le_of_not_gt fun h => (U.slope_mono hj h).ne e)

end Bank
end SwitchingUES.Waves
