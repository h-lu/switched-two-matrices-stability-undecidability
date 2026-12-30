module

public import SwitchingUES.Proof.Mesh

/-! Exact upper and lower certificates with rational tolerances. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

variable [NeZero n] [NeZero m] {R : ℕ} {q : ℝ}

theorem upper_grid_iff (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) :
    growth A < q ↔
    ∃ N : ℕ, ∃ k : ℕ, ∃ z : ℚ, 0 < N ∧ 0 < k ∧
      (∀ M ∈ grid A (N/(k:ℝ)) k, size M ≤ (z:ℝ)) ∧
      (↑(z + tol R N k) : ℝ) < exp (q*N) := by
  constructor
  · intro hq
    have hn : 0 < n := NeZero.pos _
    obtain ⟨N,hN,h⟩ := strict_horizon hq ((n:ℝ)^2) (by positivity)
    have lim : Tendsto (fun k : ℕ =>
        (n:ℝ)^2 * (worst A N + (tol R N k : ℝ)) + (tol R N k : ℝ))
        atTop (𝓝 ((n:ℝ)^2 * worst A N)) := by
      simpa using (((tol_lim R N).const_add (worst A N)).const_mul ((n:ℝ)^2)).add (tol_lim R N)
    obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (lim.eventually (gt_mem_nhds h))).exists
    obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr he)
    refine ⟨N,k,z,hN,hk,fun M hm => (grid_size ha hN hk hm).trans hz.le,?_⟩
    rw [Rat.cast_add]
    exact lt_sub_iff_add_lt.mp hz'
  rintro ⟨N,k,z,hN,hk,hz,h⟩
  rw [Rat.cast_add] at h
  exact growth_lt_iff_nat.mpr ⟨N,hN,(grid_bound ha hN hk hz).trans_lt h⟩

theorem lower_grid_iff (ha : ∀ i, ‖A i‖ ≤ (R:ℝ)) :
    q < growth A ↔
    ∃ N : ℕ, ∃ k : ℕ, 0 < N ∧ 0 < k ∧
      ∃ M ∈ grid A (N/(k:ℝ)) k,
        (n:ℝ) * exp (q*N) + n * (tol R N k : ℝ) < |M.trace| := by
  constructor
  · intro hq
    obtain ⟨N,hN,U,hu,h⟩ := trace_cut.mp hq
    have lim : Tendsto (fun k : ℕ => (n:ℝ) * exp (q*N) + n * (tol R N k : ℝ)
        + n * (tol R N k : ℝ)) atTop (𝓝 ((n:ℝ) * exp (q*N))) := by
      have t := (tol_lim R N).const_mul (n:ℝ)
      simpa using (t.const_add ((n:ℝ)*exp (q*N))).add t
    obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (lim.eventually (gt_mem_nhds h))).exists
    refine ⟨N,k,hN,hk,?_⟩
    by_contra! hn
    obtain ⟨V,hv,e⟩ := forward_grid ha hN hk hu
    have hv' : |V.trace| ≤ n*exp (q*N) + n*(tol R N k : ℝ) :=
      convexHull_min (fun M hM => hn M hM) (convex_trace _) hv
    exact he.not_ge ((trace_close e).trans (add_le_add_left hv' _))
  rintro ⟨N,k,hN,hk,V,hv,h⟩
  obtain ⟨U,hu,e⟩ := reverse_grid ha hN hk hv
  rw [norm_sub_rev] at e
  refine trace_cut.mpr ⟨N,hN,U,hu,?_⟩
  exact lt_of_add_lt_add_right (h.trans_le (trace_close e))

end SwitchingUES
