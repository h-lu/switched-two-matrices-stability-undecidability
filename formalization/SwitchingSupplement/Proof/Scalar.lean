module

public import SwitchingSupplement.Proof.Evaluation
public import SwitchingUES.Proof.Energy

/-! Nonincreasing quadratic norms and the scalar realization of a finite maximum. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


variable {m n : ℕ} {A : Family m n} {g : Quad n}

theorem quadratic_norm (g : Quad n) : IsStateNorm g.len :=
  ⟨g.nn,fun _ => g.eq_zero,g.smul,g.triangle⟩

theorem quadratic_decay
    (hd : ∀ M ∈ convexHull ℝ (range A), ∀ x, g.dot x (M.mulVec x) ≤ 0) :
    g.Contractive A := by
  intro B hb x hx s hs t _ hst
  apply Real.sqrt_le_sqrt
  have ac := g.energy_ac (hx.ac hs hst)
  apply sub_nonpos.mp
  rw [← ac.integral_deriv_eq_sub]
  have he : (∫ r in s..t, deriv (fun u => g.energy (x u)) r) ≤
      ∫ _r in s..t, (0:ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hst ac.intervalIntegrable_deriv
      intervalIntegrable_const
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ae_time.mp hb.2,ae_time.mp hx.2] with r hr dr
    intro h'
    have h : 0 ≤ r := le_trans hs h'.1
    rw [(g.energy_derivative (dr h)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hd _ (hr h) _)
  simpa using he

theorem zero_dot [NeZero n] (h : g.Contractive A) (hn : ¬ UES A) :
    ∃ M ∈ convexHull ℝ (range A), ∃ x : State n, x ≠ 0 ∧ g.dot x (M.mulVec x) = 0 := by
  obtain ⟨B,hB,x,hx,h1⟩ := Quad.contact_of_failure h hn
  have : (ae time).NeBot := ae_restrict_neBot.mpr (by simp)
  obtain ⟨r,hr,hM,d⟩ := (ae_time_pos.and (hB.2.and hx.2)).exists
  refine ⟨B r,hM,x r,fun e => ?_,?_⟩
  · have z := h1 r hr.le
    rw [e,g.zero] at z
    exact zero_ne_one z
  have c : HasDerivAt (fun t => g.energy (x t)) 0 r := by
    apply (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with u hu
    rw [← g.sq_len,h1 _ hu.le,one_pow]
  exact (mul_eq_zero.mp ((g.energy_derivative d).unique c)).resolve_left (by norm_num)

theorem growth_of_zero_mode [NeZero m] [NeZero n] (i : Fin m) (hi : A i = 0) :
    0 ≤ growth A := by
  by_contra! e
  obtain ⟨k,_,hk'⟩ := growth_lt_iff_nat.mp e
  have ht : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have he : flow (fun _ => A i) k = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let v : State n := Pi.single j 1
    have hv : Solves (fun _ => A i) (fun _ => v) := by
      refine ⟨fun _ _ => const_ac _ _ _,Eventually.of_forall fun t => ?_⟩
      rw [hi,Matrix.zero_mulVec]
      exact hasDerivAt_const t v
    rw [Matrix.one_mulVec]
    exact ((listed_cap (listed_const A i)).transition.2.2 _ hv k ht).symm
  have b := le_worst (listed_const A i) ht
  rw [he,norm_one] at b
  rw [zero_mul,Real.exp_zero] at hk'
  exact hk'.not_ge b

namespace Faces

def scalarNorm : Quad 1 := ⟨fun _ => 1,fun _ => by norm_num⟩

theorem scalar_dot (M : Mat 1 ℝ) (x : State 1) :
    scalarNorm.dot x (M.mulVec x) = M 0 0 * (x 0)^2 := by
  simp [scalarNorm,Quad.dot,Matrix.mulVec,dotProduct]
  ring

variable {B : Family m 1}

theorem scalar_contractive (h : ∀ i, B i 0 0 ≤ 0) : scalarNorm.Contractive B := by
  apply quadratic_decay
  intro M hM x
  have e : M 0 0 ≤ 0 := by
    have cv : Convex ℝ {D : Mat 1 ℝ | D 0 0 ≤ 0} := by
      intro X hx Y hy a b ha hb _
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy)
    exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) cv hM
  rw [scalar_dot]
  exact mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _)

theorem scalar_zero [NeZero m] (h : ∀ i, B i 0 0 ≤ 0) :
    growth B = 0 ↔ ∃ i, B i 0 0 = 0 := by
  have d := scalar_contractive h
  constructor
  · intro z
    by_contra! e
    obtain ⟨M,hM,x,hx,hz⟩ := zero_dot d (by rw [ues_iff,z]; simp)
    have cv : Convex ℝ {D : Mat 1 ℝ | D 0 0 < 0} := by
      intro X hx Y hy a b ha hb hab
      change X 0 0 < 0 at hx
      change Y 0 0 < 0 at hy
      have : a > 0 ∨ b > 0 := by by_contra! f; linarith [f.1,f.2]
      rcases this with pa|pb
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg pa hx)
          (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx.le)
        (mul_neg_of_pos_of_neg pb hy)
    have hn : M 0 0 < 0 := convexHull_min
      (by rintro _ ⟨i,rfl⟩; exact (h i).lt_of_ne (e i)) cv hM
    have hx' : x 0 ≠ 0 := fun f => hx (funext fun i => (congrArg x (Subsingleton.elim i 0)).trans f)
    rw [scalar_dot] at hz
    exact (mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hx')).ne hz
  rintro ⟨i,hi⟩
  apply le_antisymm d.nonpositive
  apply growth_of_zero_mode i
  ext a b
  rw [Subsingleton.elim a 0,Subsingleton.elim b 0]
  exact hi

end Faces

end SwitchingUES.Supplement
