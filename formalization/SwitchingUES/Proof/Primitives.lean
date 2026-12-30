module

public import SwitchingUES.Proof.Euler

/-! Bounds on primitive and transition increments that pass to pointwise limits. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

/-- Primitive of the matrix-valued law. -/
def prim (B : ℝ → Mat n ℝ) (t : ℝ) := ∫ r in (0 : ℝ)..t, B r

theorem Coeff.prim_bound (hb : Coeff B K) (ht : 0 ≤ t) :
    ‖prim B t‖ ≤ K*t :=
  int_norm_const ht (hb.bound.mono fun _ hx _ => hx)

theorem Coeff.prim_diff (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    prim B t - prim B s = ∫ r in s..t, B r :=
  intervalIntegral.integral_interval_sub_left (hb.int ht) (hb.int hs)

theorem Coeff.prim_shift (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    prim B (s+t) - prim B s = prim (shift B s) t := by
  rw [hb.prim_diff hs (add_nonneg hs ht)]
  unfold prim shift
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm t s]

theorem prim_slope (h : Hull A B) (hs : 0 ≤ s) (ht : 0 < t) :
    t⁻¹ • (prim B (s+t) - prim B s) ∈ convexHull ℝ (range A) := by
  obtain ⟨M,hM,e⟩ := drift_hull (shift_hull h hs) ht
  have u : prim (shift B s) t = t • M := add_left_cancel e
  rw [(hull_cap h).prim_shift hs ht.le,u,inv_smul_smul₀ ht.ne']
  exact hM

theorem Coeff.prim_lip (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖prim B t - prim B s‖ ≤ K * ‖t-s‖ := by
  rw [hb.prim_diff hs ht,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae (ae_length hb.bound hs ht)

variable [NeZero n]

theorem Coeff.flow_lip (hb : Coeff B K) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖flow B t - flow B s‖ ≤ K * exp (K*T) * ‖t-s‖ := by
  rw [hb.diff hs.1 ht.1,Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [ae_length hb.bound hs.1 ht.1] with x hx
  intro h
  have hx0 := (le_min hs.1 ht.1).trans h.1.le
  have hxt := h.2.trans (max_le hs.2 ht.2)
  have hk := hb.nonneg
  exact (norm_mul_le _ _).trans (mul_le_mul (hx h)
    ((hb.flow_norm hx0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hk)))
    (norm_nonneg _) hk)

def residue (P X : ℝ → Mat n ℝ) (s h : ℝ) :=
  h⁻¹ • (X (s+h) - X s) - (h⁻¹ • (P (s+h) - P s)) * X s

def residualBound (K s h : ℝ) := h * K^2 * exp (K*h) * exp (K*s)

theorem Coeff.residue (hb : Coeff B K) (hs : 0 ≤ s) (ht : 0 < t) :
    ‖SwitchingUES.residue (prim B) (flow B) s t‖ ≤ residualBound K s t := by
  have e : SwitchingUES.residue (prim B) (flow B) s t =
      t⁻¹ • ((flow (shift B s) t - drift (shift B s) t) * flow B s) := by
    rw [SwitchingUES.residue,hb.prim_shift hs ht.le,hb.cocycle hs ht.le,smul_mul_assoc,
      ← smul_sub,sub_mul,drift,add_mul,one_mul,prim,sub_add_eq_sub_sub]
  rw [e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have v := (hb.translated hs).euler ht.le
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul v (hb.flow_norm hs) (norm_nonneg _) (by positivity)))
    (inv_nonneg.mpr ht.le)) ?_
  unfold residualBound
  exact le_of_eq (by field_simp)

end SwitchingUES
