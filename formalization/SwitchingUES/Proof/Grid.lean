module

public import SwitchingUES.Proof.Euler
public import SwitchingUES.Proof.Products

/-! Two-sided error estimates for uniform time grids. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

/-- Left multiplication adds the last chronological hold. -/
def grid (A : Family m n) (h : ℝ) : ℕ → Set (Mat n ℝ)
  | 0 => {1}
  | k+1 => {M | ∃ i N, N ∈ grid A h k ∧ M = step h (A i) * N}

def gridError (K h : ℝ) (k : ℕ) := k * (K*h)^2 * exp (K*(k*h))

variable {X Y U V : Mat n ℝ} {k : ℕ} {h : ℝ}

theorem grid_extend (hx : X ∈ convexHull ℝ (range A)) (hy : Y ∈ convexHull ℝ (grid A h k)) :
    step h X * Y ∈ convexHull ℝ (grid A h (k+1)) := by
  let C := convexHull ℝ (grid A h (k+1))
  have hc : Convex ℝ C := convex_convexHull _ _
  have f : Convex ℝ {M | step h M * Y ∈ C} := by
    intro M hm N hn a b ha hb e
    have p := hc hm hn ha hb e
    change step _ _ * Y ∈ C
    rw [show step h (a • M + b • N) = a • step h M + b • step h N by
      simp only [step,smul_add,smul_comm h a,smul_comm h b]
      rw [add_add_add_comm (a • (1:Mat n ℝ)),← add_smul,e,one_smul],
      add_mul,smul_mul_assoc,smul_mul_assoc]
    exact p
  refine convexHull_min (t := {M | step h M * Y ∈ C}) ?_ f hx
  rintro _ ⟨i,rfl⟩
  refine convexHull_min ?_ (hc.linear_preimage (LinearMap.mulLeft ℝ (step h (A i)))) hy
  intro N hn
  exact subset_convexHull ℝ _ (show step h (A i) * N ∈ grid A h (k+1) from
    ⟨i,N,hn,rfl⟩)

theorem telescope (hu : ‖U‖ ≤ exp (K*(k*h))) (hy : ‖Y‖ ≤ exp (K*h))
    (hxy : ‖X-Y‖ ≤ (K*h)^2 * exp (K*h)) (huv : ‖U-V‖ ≤ gridError K h k) :
    ‖X*U - Y*V‖ ≤ gridError K h (k+1) := by
  have e : X*U - Y*V = (X-Y)*U + Y*(U-V) := by rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hxy hu (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hy huv (norm_nonneg _) (Real.exp_pos _).le))) ?_)
  rw [gridError,gridError,Nat.cast_succ,show K*(((k:ℝ)+1)*h) = K*h+K*(k*h) by ring,
    Real.exp_add]
  exact le_of_eq (by ring)

variable [NeZero n]

theorem flow_grid (hb : Hull A B) (hk : 0 ≤ K) (ha : ∀ i, ‖A i‖ ≤ K)
    (hh : 0 < h) (k : ℕ) :
    ∃ M ∈ convexHull ℝ (grid A h k), ‖flow B (k*h) - M‖ ≤ gridError K h k := by
  have hc := hull_coeff hb hk ha
  induction k with
  | zero => exact ⟨1,subset_convexHull ℝ _ (by simp [grid]),by simp [hc.flow_zero,gridError]⟩
  | succ k ih =>
    have hkh : 0 ≤ (k:ℝ)*h := by positivity
    obtain ⟨Y,hy,hxy⟩ := one_step (shift_hull hb hkh) ha hk hh
    obtain ⟨V,hv,huv⟩ := ih
    refine ⟨_,grid_extend hy hv,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,hc.cocycle hkh hh.le]
    exact telescope (hc.flow_norm hkh) (step_bound (cap_hull A hy ha) hh.le) hxy huv

variable [NeZero m]

theorem grid_flow (hk : 0 ≤ K) (ha : ∀ i, ‖A i‖ ≤ K) (hh : 0 < h)
    (hv : V ∈ grid A h k) :
    ∃ U, Reach A (k*h) U ∧ ‖U - V‖ ≤ gridError K h k := by
  induction k generalizing V with
  | zero =>
    obtain rfl : V = 1 := hv
    exact ⟨1,by simpa using reach_zero A,by simp [gridError]⟩
  | succ k ih =>
    obtain ⟨i,W,hw,rfl⟩ := hv
    obtain ⟨U,⟨B,hb,rfl⟩,he⟩ := ih hw
    have hkh : 0 ≤ (k:ℝ)*h := by positivity
    have hc := listed_const A i
    have hx := (hull_coeff (listedHull hc) hk ha).euler hh.le
    rw [drift_const] at hx
    have hu := (hull_coeff (listedHull hb) hk ha).flow_norm hkh
    refine ⟨_,?_,telescope hu (step_bound (ha i) hh.le) hx he⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact Reach.mul ⟨_,hc,rfl⟩ ⟨_,hb,rfl⟩ hh.le hkh

end SwitchingUES
