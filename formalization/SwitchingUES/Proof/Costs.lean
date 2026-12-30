module

public import SwitchingUES.Proof.UniformPulse

/-! Real magnitude and sign estimates. The wrong sign on a full positive half-turn forces the rate to change sign. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {a : Data k} {s : ℝ}

theorem Small.rate_bound (h : B.Small) (ha : Bounded a) (s : ℝ) : |B.rate s a| < 1/4 := by
  have e := (h s a ha).2
  have hu : |a none * Real.sin s ^ (2*n+1)| ≤ 1 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (Real.abs_sin_le_one _))).trans (ha none)
  rw [abs_le] at hu
  rw [abs_lt] at e ⊢
  constructor <;> linarith

theorem Small.pos (h : B.Small) (ha : Bounded a) (hs : 0 ≤ s) (ht : s ≤ Real.pi)
    (hc : a none = 1) : 0 < B.rate s a := by
  have e := (abs_lt.mp (h s a ha).2).1
  rw [hc] at e
  linarith [pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs ht) (2*n+1)]

theorem Small.end_pos (h : B.Small) (ha : Bounded a) : 0 < B.rate Real.pi a := by
  have e := (abs_lt.mp (h Real.pi a ha).2).1
  rw [Real.sin_pi,zero_pow (by omega : 2*n+1 ≠ 0)] at e
  linarith

theorem Small.wrong (h : B.Small) (ha : Bounded a) (hc : a none = -1) :
    B.rate (Real.pi/2) a < 0 := by
  have e := (abs_lt.mp (h (Real.pi/2) a ha).2).2
  rw [hc,Real.sin_pi_div_two,one_pow] at e
  linarith

theorem cost_real (B : Setup n k) (s : ℝ) (a : Data k) :
    (B.cost s a : ℂ) = dot (B.position (angle s) (cx a)) (B.position (angle s) (cx a)) := by
  have he : reflect (B.position (angle s) (cx a)) = B.position (angle s) (cx a) :=
    by simpa using (B.star_position (angle s) (cx a)).symm
  rw [cost,size_eq,show (fun i => conj (B.position (angle s) (cx a) i)) =
    B.position (angle s) (cx a) from he,zero_mul,add_zero]

def fuel (B : Setup n k) (s : ℝ) (a : Data k) := Real.sqrt (1 - B.cost s a)

theorem Small.fuel_pos (h : B.Small) (ha : Bounded a) (s) : 1/2 < B.fuel s a := by
  unfold fuel
  exact (Real.lt_sqrt (by norm_num)).mpr (by linarith [(h s a ha).1])

theorem Small.energy (h : B.Small) (ha : Bounded a) (s) :
    Waves.energy (B.position (angle s) (cx a)) (B.fuel s a) = 1 := by
  have e := Real.sq_sqrt (show 0 ≤ 1 - B.cost s a by linarith [(h s a ha).1])
  rw [Waves.energy,← B.cost_real,fuel,← sq,← Complex.ofReal_pow,e]
  simp

theorem Small.control (h : B.Small) (ha : Bounded a) (hs : 0 ≤ s) (ht : s ≤ Real.pi)
    (hc : a none = 1) :
    B.rate s a / B.fuel s a ∈ Ioc (0:ℝ) (1/2) := by
  have hf := h.fuel_pos ha s
  have hp : 0 < B.fuel s a := by linarith
  exact ⟨div_pos (h.pos ha hs ht hc) hp,(div_le_iff₀ hp).mpr
    (by linarith [(abs_lt.mp (h.rate_bound ha s)).2])⟩

theorem z_bound (h : B.Small) (ha : Bounded a) (s : ℝ)
    {c : ℂ} (hc : (c.re:ℂ) = c) (hu : Waves.energy (B.position (angle s) (cx a)) c = 1) :
    1/2 < |c.re| := by
  rw [Waves.energy,← B.cost_real,← hc] at hu
  have e : B.cost s a + c.re * c.re = 1 := by exact_mod_cast hu
  nlinarith [(h s a ha).1,sq_abs c.re,abs_nonneg c.re]

end Setup
end SwitchingUES.Waves
