module

public import SwitchingUES.Proof.Shift

/-! Finite positive worst-case norms, the real-horizon limit, and the strict UES criterion. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp log)

def worst (A : Family m n) (t : ℝ) := sSup (normsAt A t)

def quotients (A : Family m n) : Set ℝ :=
  {q | ∃ t : ℝ, 0 < t ∧ q = log (worst A t) / t}

def growth (A : Family m n) := sInf (quotients A)

variable [NeZero m] [NeZero n]

omit [NeZero m] in
theorem flow_mem (h : Listed A B) (t : ℝ) : ‖flow B t‖ ∈ normsAt A t :=
  ⟨_,_,h,(listed_cap h).transition,rfl⟩

theorem norms_ne (A : Family m n) (t : ℝ) : (normsAt A t).Nonempty :=
  ⟨_,flow_mem (listed_const A 0) t⟩

omit [NeZero m] in
theorem norms_bound (A : Family m n) (ht : 0 ≤ t) :
    exp (cap A * t) ∈ upperBounds (normsAt A t) := by
  rintro _ ⟨B,Φ,h,d,rfl⟩
  rw [(listed_cap h).flow_eq d ht]
  exact (listed_cap h).flow_norm ht

omit [NeZero m] in
theorem le_worst (h : Listed A B) (ht : 0 ≤ t) : ‖flow B t‖ ≤ worst A t :=
  le_csSup ⟨_,norms_bound A ht⟩ (flow_mem h t)

theorem worst_le {c : ℝ} (ht : 0 ≤ t) (h : ∀ B, Listed A B → ‖flow B t‖ ≤ c) :
    worst A t ≤ c := by
  refine csSup_le (norms_ne A t) ?_
  rintro _ ⟨B,Φ,hb,d,rfl⟩
  rw [(listed_cap hb).flow_eq d ht]
  exact h B hb

theorem worst_upper (A : Family m n) (ht : 0 ≤ t) : worst A t ≤ exp (cap A * t) :=
  csSup_le (norms_ne A t) (norms_bound A ht)

theorem worst_lower (A : Family m n) (ht : 0 ≤ t) : exp (-(cap A * t)) ≤ worst A t :=
  let h := listed_const A 0
  ((listed_cap h).lower ht).trans (le_worst h ht)

theorem worst_pos (A : Family m n) (ht : 0 ≤ t) : 0 < worst A t :=
  (Real.exp_pos _).trans_le (worst_lower A ht)

theorem worst_submul (A : Family m n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    worst A (s+t) ≤ worst A s * worst A t := by
  apply worst_le (add_nonneg hs ht)
  intro B h
  rw [(listed_cap h).cocycle hs ht,mul_comm (worst A s)]
  exact (norm_mul_le _ _).trans <| mul_le_mul (le_worst (shift_listed h hs) ht)
    (le_worst h hs) (norm_nonneg _) (worst_pos _ ht).le

omit [NeZero m] [NeZero n] in
theorem quotients_ne (A : Family m n) : (quotients A).Nonempty :=
  ⟨_,1,one_pos,rfl⟩

theorem quotients_bdd (A : Family m n) : BddBelow (quotients A) := by
  refine ⟨-cap A,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [le_div_iff₀ ht,neg_mul]
  exact (Real.le_log_iff_exp_le (worst_pos A ht.le)).mpr (worst_lower A ht.le)

theorem growth_le (A : Family m n) (ht : 0 < t) :
    growth A ≤ log (worst A t) / t :=
  csInf_le (quotients_bdd A) ⟨t,ht,rfl⟩

theorem exp_growth_le (A : Family m n) (ht : 0 < t) :
    exp (growth A * t) ≤ worst A t :=
  (Real.le_log_iff_exp_le (worst_pos A ht.le)).mp ((le_div_iff₀ ht).mp (growth_le A ht))

omit [NeZero m] [NeZero n] in
theorem split_time (ht : 0 ≤ t) (hs : 0 < s) :
    ∃ (k : ℕ) (r : ℝ), 0 ≤ r ∧ r < s ∧ t = k*s + r := by
  let k := ⌊t / s⌋₊
  have h1 : (k:ℝ)*s ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht hs.le))
  have h2 : t < ((k:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  exact ⟨k,t-k*s,sub_nonneg.mpr h1,by linarith,by ring⟩

omit [NeZero m] [NeZero n] in
/-- Iterating a bound on whole blocks also controls the final incomplete block. -/
theorem block_control {f : ℝ → ℝ} {a C : ℝ}
    (hs : 0 < s) (h : ∀ u : ℝ, 0 ≤ u → f (s + u) ≤ exp (a*s) * f u)
    (hr : ∀ u : ℝ, 0 ≤ u → u < s → f u ≤ C * exp (a*u)) (ht : 0 ≤ t) :
    f t ≤ C * exp (a*t) := by
  obtain ⟨k,r,hr0,hrs,rfl⟩ := split_time ht hs
  clear ht
  induction k with
  | zero => simpa using hr r hr0 hrs
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ s,add_assoc]
    refine (h _ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le) hr0)).trans ?_
    rw [mul_add a s,Real.exp_add,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

theorem growth_bound {q : ℝ} (hq : growth A < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → worst A t ≤ C * exp (q*t) := by
  obtain ⟨_,⟨s,hs,rfl⟩,he⟩ := exists_lt_of_csInf_lt (quotients_ne A) hq
  have hw : worst A s ≤ exp (q*s) :=
    (Real.log_le_iff_le_exp (worst_pos A hs.le)).mp ((div_lt_iff₀ hs).mp he).le
  refine ⟨exp ((cap A + |q|)*s),Real.exp_pos _,fun t ht => block_control hs ?_ ?_ ht⟩
  · intro u hu
    exact (worst_submul A hs.le hu).trans (mul_le_mul_of_nonneg_right hw (worst_pos A hu).le)
  · intro u hu hus
    refine (worst_upper A hu).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left hus.le (add_nonneg (cap_nonneg A) (abs_nonneg q))
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs q) hu]

theorem log_upper {C q : ℝ} (hc : 0 < C) (ht : 0 < t)
    (h : worst A t ≤ C * exp (q*t)) : log (worst A t) / t ≤ log C / t + q := by
  have hx := Real.log_le_log (worst_pos A ht.le) h
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hx
  rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
  exact hx

theorem growth_limit (A : Family m n) :
    Tendsto (fun t => log (worst A t) / t) atTop (𝓝 (growth A)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (growth_le A ht)
  obtain ⟨q,hq,hbq⟩ := exists_between hb
  obtain ⟨C,hc,h⟩ := growth_bound hq
  have hd : Tendsto (fun t : ℝ => log C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),hd.eventually (gt_mem_nhds (sub_pos.mpr hbq))]
    with t ht hdt
  exact (log_upper hc ht (h t ht.le)).trans_lt (lt_sub_iff_add_lt.mp hdt)

theorem has_growth (A : Family m n) : HasExponent A (growth A) :=
  ⟨fun _ h => has_transition h,fun t ht =>
    ⟨norms_ne A t,⟨_,norms_bound A ht⟩,worst_pos A ht⟩,growth_limit A⟩

theorem growth_of_bound {q C : ℝ} (hc : 0 < C)
    (h : ∀ t, 0 ≤ t → worst A t ≤ C * exp (q*t)) : growth A ≤ q := by
  have hd : Tendsto (fun t : ℝ => log C / t + q) atTop (𝓝 q) := by
    have e : Tendsto (fun t : ℝ => log C / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using e.add_const q
  refine le_of_tendsto_of_tendsto (growth_limit A) hd ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using log_upper hc ht (h t ht.le)

theorem ues_iff (A : Family m n) : UES A ↔ growth A < 0 := by
  constructor
  · rintro ⟨C,η,hc,hη,h⟩
    refine lt_of_le_of_lt (growth_of_bound (A := A) (q := -η) hc ?_) (neg_neg_of_pos hη)
    intro t ht
    apply worst_le ht
    intro B hb
    obtain ⟨Φ,hΦ,hd⟩ := h B hb
    rw [← (listed_cap hb).flow_eq hΦ ht]
    exact hd t ht
  intro h
  obtain ⟨q,hq,h0⟩ := exists_between h
  obtain ⟨C,hc,hd⟩ := growth_bound hq
  refine ⟨C,-q,hc,neg_pos.mpr h0,fun B hb => ⟨_,(listed_cap hb).transition,fun t ht => ?_⟩⟩
  rw [neg_neg]
  exact (le_worst hb ht).trans (hd _ ht)

theorem growth_lt_iff_nat {q : ℝ} : growth A < q ↔
    ∃ N : ℕ, 0 < N ∧ worst A N < exp (q*N) := by
  constructor
  · intro h
    have hl := (growth_limit A).comp tendsto_natCast_atTop_atTop
    obtain ⟨N,hN,e⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (hl.eventually (gt_mem_nhds h))).exists
    have hp : (0:ℝ) < N := by positivity
    exact ⟨N,hN,(Real.log_lt_iff_lt_exp (worst_pos _ hp.le)).mp ((div_lt_iff₀ hp).mp e)⟩
  rintro ⟨N,hN,h⟩
  have hp : (0:ℝ) < N := by positivity
  exact (growth_le _ hp).trans_lt ((div_lt_iff₀ hp).mpr
    ((Real.log_lt_iff_lt_exp (worst_pos _ hp.le)).mpr h))

def inputGrowth (a : Input) : ℝ := growth a.real

theorem input_spec (a : Input) :
    HasExponent a.real (inputGrowth a) ∧ (UES a.real ↔ inputGrowth a < 0) := by
  let : NeZero a.modes := ⟨a.hm.ne'⟩
  let : NeZero a.order := ⟨a.hn.ne'⟩
  exact ⟨has_growth a.real,ues_iff a.real⟩

end SwitchingUES
