module

public import SwitchingUES.Proof.Limits
public import SwitchingUES.Proof.Products

/-! The diagonal quadratic metric used by the single-entry realization. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

structure Quad (n : ℕ) where
  w : Fin n → ℝ
  bounds : ∀ i, 1/2 ≤ w i ∧ w i ≤ 1

theorem weightBounds (L : Line) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (i : Fin L.order) :
    1/2 ≤ L.weight s i ∧ L.weight s i ≤ 1 := by
  have hp : 0 < 1 + s := by linarith [hs.1]
  unfold Line.weight
  split
  · rw [← one_div, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith [hs.1, hs.2]
  · norm_num

def Line.quad (L : Line) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Quad L.order :=
  ⟨L.weight s,weightBounds L s hs⟩

def eucl (v : State n) : ℝ := ‖(WithLp.toLp 2 v : Space n)‖

theorem eucl_eq (v : State n) : eucl v = Real.sqrt (∑ i, (v i)^2) := by
  simp [eucl,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]

theorem sup_le_eucl (v : State n) : ‖v‖ ≤ eucl v :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 v : Space n))).mpr
    fun i => PiLp.norm_apply_le (WithLp.toLp 2 v : Space n) i

theorem eucl_mv (M : Mat n ℝ) (v : State n) : eucl (M.mulVec v) ≤ ‖M‖ * eucl v :=
  Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)

namespace Quad

variable (g : Quad n)

def energy (v : State n) : ℝ := ∑ i, g.w i * (v i)^2
def len (v : State n) : ℝ := Real.sqrt (g.energy v)
def dot (u v : State n) : ℝ := ∑ i, g.w i * u i * v i

theorem pos (i) : 0 < g.w i := lt_of_lt_of_le (by norm_num) (g.bounds i).1

theorem energy_nonneg (v) : 0 ≤ g.energy v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (g.pos i).le (sq_nonneg _)

theorem sq_len (v) : (g.len v)^2 = g.energy v := Real.sq_sqrt (g.energy_nonneg _)

theorem nn (v) : 0 ≤ g.len v := Real.sqrt_nonneg _

@[simp] theorem zero : g.len 0 = 0 := by simp [len,energy]

theorem continuous : Continuous g.len := by unfold len energy; fun_prop

theorem upper (v) : g.len v ≤ eucl v := by
  rw [eucl_eq]
  exact Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (sq_nonneg _) (g.bounds i).2

theorem lower (v) : eucl v ≤ 2*g.len v := by
  have e : (eucl v)^2 ≤ 2 * (g.len v)^2 := by
    rw [eucl_eq,Real.sq_sqrt (by positivity),g.sq_len,energy,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [(g.bounds i).1])
  nlinarith [sq_nonneg (g.len v),g.nn v]

theorem eq_zero {v} : g.len v = 0 ↔ v = 0 := by
  refine ⟨fun e => ?_,fun e => e.symm ▸ g.zero⟩
  apply norm_le_zero_iff.mp
  exact (sup_le_eucl v).trans ((g.lower v).trans_eq (by rw [e,mul_zero]))

theorem positive {v} (hv : v ≠ 0) : 0 < g.len v :=
  (g.nn v).lt_of_ne fun e => hv (g.eq_zero.mp e.symm)

private def scale : State n →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun i => Real.sqrt (g.w i) * x i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' a x := by
    ext i
    change Real.sqrt (g.w i) * (a * x i) = a * (Real.sqrt (g.w i) * x i)
    ring

private theorem as_norm (v) : g.len v = ‖g.scale v‖ := by
  rw [len,energy,EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change g.w i * (v i)^2 = ‖Real.sqrt (g.w i) * v i‖^2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (g.pos i).le]

theorem triangle (u v) : g.len (u+v) ≤ g.len u + g.len v := by
  rw [g.as_norm,g.as_norm,g.as_norm,map_add]
  exact norm_add_le _ _

theorem smul (c : ℝ) (v) : g.len (c • v) = |c| * g.len v := by
  rw [g.as_norm,g.as_norm,map_smul,norm_smul,Real.norm_eq_abs]

theorem bound {M : Mat n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, g.len (M.mulVec v) ≤ c * g.len v) : ‖M‖ ≤ 2*c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    _ = eucl (M.mulVec x.ofLp) := by rw [eucl,← Matrix.ofLp_toEuclideanCLM,WithLp.toLp_ofLp]
    _ ≤ 2 * g.len (M.mulVec x.ofLp) := g.lower _
    _ ≤ 2 * (c * g.len x.ofLp) := by gcongr; exact h _
    _ ≤ 2 * (c * eucl x.ofLp) := by gcongr; exact g.upper _
    _ = _ := by rw [eucl,WithLp.toLp_ofLp,mul_assoc]

theorem normalize {M : Mat n ℝ} {c : ℝ}
    (h : ∀ v, g.len v = 1 → g.len (M.mulVec v) ≤ c) :
    ∀ v, g.len (M.mulVec v) ≤ c * g.len v := by
  intro v
  by_cases z : v = 0
  · simp [z]
  have hp := g.positive z
  have e := h ((g.len v)⁻¹ • v) (by
    rw [g.smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
  rw [Matrix.mulVec_smul,g.smul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm] at e
  exact e

def Contractive (A : Family m n) : Prop :=
  ∀ B, Hull A B → ∀ x, Solves B x → AntitoneOn (fun t => g.len (x t)) (Ici 0)

def Lossless (B : ℝ → Mat n ℝ) : Prop :=
  ∃ x, Solves B x ∧ ∀ t : ℝ, 0 ≤ t → g.len (x t) = 1

def Contact (A : Family m n) := ∃ B, Hull A B ∧ g.Lossless B

variable {g} [NeZero n]

theorem Contractive.mv (h : g.Contractive A) (hb : Hull A B) (ht : 0 ≤ t) (v : State n) :
    g.len ((flow B t).mulVec v) ≤ g.len v := by
  have hc := hull_cap hb
  have e := h _ hb _ (hc.solves v) (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  simpa only [hc.flow_zero,Matrix.one_mulVec] using e

theorem Contractive.bound (h : g.Contractive A) (hb : Hull A B) (ht : 0 ≤ t) :
    ‖flow B t‖ ≤ 2 := by
  simpa only [mul_one] using g.bound (M := flow B t) zero_le_one
    (fun v => by rw [one_mul]; exact h.mv hb ht v)

theorem Contractive.nonpositive [NeZero m] (h : g.Contractive A) : growth A ≤ 0 := by
  apply growth_of_bound (C := 2) (by norm_num)
  intro t ht
  rw [zero_mul,Real.exp_zero,mul_one]
  exact worst_le ht fun _ hb => h.bound (listedHull hb) ht

end Quad
end SwitchingUES
