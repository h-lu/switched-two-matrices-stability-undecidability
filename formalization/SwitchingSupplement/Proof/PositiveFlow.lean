module

public import SwitchingSupplement.Proof.Perturb
public import SwitchingUES.Proof.Size

/-! Positivity of transitions for arbitrary measurable hull laws. The checked Euler error estimate controls each entry as the mesh goes to zero. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


variable {l : ℕ} {G : Family 2 l} {B : ℝ → Mat l ℝ} {t : ℝ}

theorem step_nonnegative (a : StrictMetzler G) {h : ℝ} (p : 0 < h)
    (r : cap G * h ≤ 1) (j i u) : 0 ≤ step h (G j) i u := by
  rw [step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases ne : i = u
  · rw [ite_eq_left ne]
    have e := (abs_le.mp ((entry_le (G j) i u).trans (le_cap G j))).1
    linarith [mul_le_mul_of_nonneg_left e p.le]
  rw [ite_eq_right ne,zero_add]
  exact (mul_pos p (a j i u ne)).le

theorem grid_nonnegative (a : StrictMetzler G) {h : ℝ} (p : 0 < h)
    (r : cap G * h ≤ 1) {k : ℕ} {M : Mat l ℝ}
    (b : M ∈ convexHull ℝ (grid G h k)) (i j : Fin l) : 0 ≤ M i j := by
  let S := {U : Mat l ℝ | ∀ x y, 0 ≤ U x y}
  have c : Convex ℝ S := by
    intro U u V v α β ha hb _ x y
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (u x y)) (mul_nonneg hb (v x y))
  have s (m : ℕ) : grid G h m ⊆ S := by
    induction m with
    | zero =>
      intro U u x y
      rw [grid,mem_singleton_iff] at u
      subst U; rw [Matrix.one_apply]; split <;> norm_num
    | succ m ih =>
      rintro _ ⟨l,U,u,rfl⟩ x y
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (step_nonnegative a p r l x b) (ih u b y)
  exact (convexHull_min (s k) c b) i j

theorem flow_nonnegative [NeZero l] (a : StrictMetzler G) (b : Hull G B)
    (ht : 0 ≤ t) (i j : Fin l) : 0 ≤ flow B t i j := by
  rcases ht.eq_or_lt with e|h
  · subst t; rw [(hull_cap b).flow_zero,Matrix.one_apply]; split <;> norm_num
  by_contra! ne
  let ε := -(flow B t i j)
  let c := (cap G*t)^2 * Real.exp (cap G*t)
  have hp : 0 < ε := neg_pos.mpr ne
  obtain ⟨k,hk⟩ := exists_nat_gt (max (cap G*t) (c/ε))
  have p := (le_max_left _ _).trans_lt hk
  have k0 := (mul_nonneg (cap_nonneg _) h.le).trans_lt p
  have e := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hk)
  have hr : cap G * (t/k) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ k0,one_mul]
    exact p.le
  obtain ⟨U,u,v⟩ := flow_grid b (cap_nonneg G) (le_cap G) (div_pos h k0) k
  have z := grid_nonnegative a (div_pos h k0) hr u i j
  have w : gridError (cap G) (t/k) k = c/k := by
    rw [gridError,mul_div_cancel₀ _ k0.ne']
    unfold c
    field_simp
  rw [w,mul_div_cancel₀ _ k0.ne'] at v
  have s := (entry_le _ i j).trans_lt (v.trans_lt ((div_lt_iff₀' k0).mpr e))
  rw [Matrix.sub_apply,abs_lt] at s
  unfold ε at s
  linarith

end SwitchingUES.Supplement.Positive
