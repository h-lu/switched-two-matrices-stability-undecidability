module

public import SwitchingUES.Proof.Density
public import SwitchingUES.Proof.TraceCut
public import SwitchingSupplement.Proof.Model

/-! Finite-list convexification at arbitrary horizons, extending the two-mode estimates in A. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


variable {m n l : ℕ} {A : Family m n} {V : Family l n}
    {B D : ℝ → Mat n ℝ} {s t T : ℝ}

def Inside (A : Family m n) (V : Family l n) : Prop :=
  ∀ i, A i ∈ convexHull ℝ (range V)

theorem Inside.hull (sub : Inside A V) (h : Hull A B) : Hull V B := by
  refine ⟨h.1,h.2.mono fun _ h' => convexHull_min ?_ (convex_convexHull ℝ _) h'⟩
  rintro _ ⟨i,rfl⟩
  exact sub i

theorem splice_hull (h : Hull A B) (d : Hull A D) (s : ℝ) :
    Hull A (splice B D s) := by
  constructor
  · refine (@Measurable.ite _ _ _ _ _ _ (fun t : ℝ => t < s)
      (fun _ => inferInstance) measurableSet_Iio h.1.measurable_mk
      (d.1.measurable_mk.comp (measurable_id.sub_const s))).aemeasurable.congr ?_
    apply ae_time.mpr
    filter_upwards [ae_time.mp h.1.ae_eq_mk,
      (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae
        (ae_time.mp d.1.ae_eq_mk)] with t ht hd
    intro ht0
    by_cases u : t < s
    · simpa [splice,u] using (ht ht0).symm
    simpa [splice,u] using (hd (sub_nonneg.mpr (le_of_not_gt u))).symm
  apply ae_time.mpr
  filter_upwards [ae_time.mp h.2,
    (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae
      (ae_time.mp d.2)] with t ht hd
  intro ht0
  by_cases u : t < s
  · simpa [splice,u] using ht ht0
  simpa [splice,u] using hd (sub_nonneg.mpr (le_of_not_gt u))

theorem average_realization {M : Mat n ℝ} (hM : M ∈ convexHull ℝ (range A)) (ht : 0 ≤ t) :
    ∃ D, Listed A D ∧ prim D t = t • M := by
  let S := {X : Mat n ℝ | ∀ u : ℝ, 0 ≤ u → ∃ D, Listed A D ∧ prim D u = u • X}
  have hS : Convex ℝ S := by
    intro X hx Y hy a b ha hb he u hu
    have h1 := mul_nonneg hu ha
    have h2 := mul_nonneg hu hb
    obtain ⟨B,hB,eB⟩ := hx _ h1
    obtain ⟨D,hD,eD⟩ := hy _ h2
    have e : u*a+u*b=u := by rw [← mul_add,he,mul_one]
    refine ⟨_,splice_listed hB hD (u*a),?_⟩
    have p := prim_splice hB hD h1 h2
    rw [e,eB,eD] at p
    rw [p,smul_add,smul_smul,smul_smul]
  have h : range A ⊆ S := by
    rintro _ ⟨i,rfl⟩ u _
    exact ⟨_,listed_const A i,by simp [prim]⟩
  exact convexHull_min h hS hM _ ht

variable [NeZero n]

theorem splice_flow (h : Hull A B) (d : Hull A D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (splice B D s) (s+t) = flow D t * flow B s := by
  have hp := hull_cap (splice_hull h d s)
  have l : splice B D s =ᵐ[volume.restrict (Ico 0 s)] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using ite_eq_left hx.2
  rw [hp.cocycle hs ht,hp.interval_eq (hull_cap h) hs l,
    (hp.translated hs).ae_eq (hull_cap d) ht (shift_splice B D s)]

omit [NeZero n] in
theorem match_drift (hb : Hull A B) (ht : 0 < t) :
    ∃ D, Listed A D ∧ drift B t = drift D t := by
  obtain ⟨M,hM,hm⟩ := drift_hull hb ht
  obtain ⟨D,hD,e⟩ := average_realization hM ht.le
  exact ⟨D,hD,hm.trans (congrArg (1 + ·) e.symm)⟩

open Real (exp)

theorem hull_cell_density (hb : Hull A B) (ht : 0 < t) :
    ∃ D, Listed A D ∧
      ‖flow B t - flow D t‖ ≤ 2 * ((cap A*t)^2 * exp (cap A*t)) := by
  obtain ⟨D,hd,e⟩ := match_drift hb ht
  refine ⟨D,hd,?_⟩
  have h := (hull_cap hb).euler ht.le
  rw [e] at h
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub (flow B t) (drift D t) (flow D t)).trans ?_
  rw [norm_sub_rev (drift D t)]
  exact add_le_add h ((listed_cap hd).euler ht.le)

variable [NeZero m]

theorem finite_density (hb : Hull A B) (ht : 0 < t) (k : ℕ) :
    ∃ D, Listed A D ∧
      ‖flow B (k*t) - flow D (k*t)‖ ≤ 2 * gridError (cap A) t k := by
  have hc := hull_cap hb
  induction k with
  | zero =>
    refine ⟨_,listed_const A 0,?_⟩
    simp [hc.flow_zero,(listed_cap (listed_const A 0)).flow_zero,gridError]
  | succ k ih =>
    have hkt : 0 ≤ (k:ℝ)*t := by positivity
    obtain ⟨D,hd,e⟩ := ih
    obtain ⟨X,hx,f⟩ := hull_cell_density (shift_hull hb hkt) ht
    refine ⟨_,splice_listed hd hx (k*t),?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,hc.cocycle hkt ht.le,flow_splice hd hx hkt ht.le]
    have eq (a b c d : Mat n ℝ) : a*b - c*d = (a-c)*b + c*(b-d) := by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
    rw [eq]
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul f (hc.flow_norm hkt) (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul ((listed_cap hx).flow_norm ht.le) e (norm_nonneg _)
        (Real.exp_pos _).le))) ?_)
    rw [gridError,gridError,Nat.cast_succ,
      show cap A*(((k:ℝ)+1)*t) = cap A*t+cap A*(k*t) by ring,Real.exp_add]
    exact le_of_eq (by ring)

theorem hull_density (hb : Hull A B) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, Listed A D ∧ ‖flow B T - flow D T‖ ≤ ε := by
  let c := 2 * (cap A*T)^2 * exp (cap A*T)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (c/ε))
  have hk' : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  have e := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨D,hd,u⟩ := finite_density hb (div_pos hT hk') k
  have h : 2 * gridError (cap A) (T/k) k = c/k := by
    rw [gridError,mul_div_cancel₀ _ hk'.ne']
    unfold c
    field_simp
  rw [h,mul_div_cancel₀ _ hk'.ne'] at u
  exact ⟨D,hd,u.trans ((div_le_iff₀' hk').mpr e.le)⟩


theorem hull_closure (hb : Hull A B) (ht : 0 ≤ t) :
    flow B t ∈ closure {M | Reach A t M} := by
  rcases ht.eq_or_lt with e | h
  · subst t
    rw [(hull_cap hb).flow_zero]
    exact subset_closure (reach_zero A)
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨D,hd,hu⟩ := hull_density hb h (half_pos he)
  exact ⟨_,⟨D,hd,rfl⟩,by rw [dist_eq_norm]; exact hu.trans_lt (half_lt_self he)⟩

theorem hull_worst (hb : Hull A B) (ht : 0 ≤ t) : ‖flow B t‖ ≤ worst A t :=
  closure_minimal (show {M | Reach A t M} ⊆ {M | ‖M‖ ≤ worst A t} from
    fun _ h => Reach.norm h ht) (isClosed_le continuous_norm continuous_const)
      (hull_closure hb ht)

theorem hull_trace (hb : Hull A B) (ht : 0 ≤ t) :
    |(flow B t).trace| ≤ n * Real.exp (growth A * t) := by
  have c : Continuous (fun M : Mat n ℝ => |M.trace|) := by
    unfold Matrix.trace
    fun_prop
  exact closure_minimal (show {M | Reach A t M} ⊆
    {M | |M.trace| ≤ n * Real.exp (growth A * t)} from
    fun _ h => Reach.trace_le h ht le_rfl) (isClosed_le c continuous_const)
      (hull_closure hb ht)

variable [NeZero l]

theorem Inside.worst (h : Inside A V) (ht : 0 ≤ t) :
    worst A t ≤ worst V t := worst_le ht fun _ hb => hull_worst (h.hull (listedHull hb)) ht

theorem Inside.growth (h : Inside A V) : growth A ≤ growth V := by
  apply le_of_not_gt
  intro h'
  obtain ⟨k,hk,e⟩ := growth_lt_iff_nat.mp h'
  have p : (0:ℝ) < k := by exact_mod_cast hk
  exact e.not_ge ((exp_growth_le A p).trans (h.worst p.le))

end SwitchingUES.Supplement
