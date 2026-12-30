module

public import SwitchingSupplement.Proof.Contact

/-! Strict contraction on each adjacent quotient forces a strictly smaller exponent. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open Real (exp)
open ImpulsiveProof

variable {m l n : ℕ} [NeZero l] [NeZero n] {V : Family l n} {A : Family m n}
    {F : Flag V} {i : Fin F.r} {x : Space n} {M : Endom n} {T K η : ℝ}

def scaled (V : Family l n) (A : Family m n) (T η : ℝ) : Set (Endom n) :=
  {M | ∃ B, Hull A B ∧ M = η⁻¹ • op (growth V) B T}

theorem scaled_in (hs : Inside A V) (ht : 0 ≤ T) (η : ℝ) :
    scaled V A T η ⊆ algebraOf V := by
  rintro _ ⟨B,hB,rfl⟩
  exact (algebraOf V).smul_mem (in_algebra (op_mem (hs.hull hB) ht)) _

omit [NeZero l] in
theorem scaled_bound (V : Family l n) (A : Family m n) (ht : 0 ≤ T) (η : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ M ∈ scaled V A T η, ‖M‖ ≤ H := by
  let C := ‖η⁻¹‖ * (exp (-(growth V*T)) * exp (cap A*T))
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  rw [norm_smul,op_norm]
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hull_cap hB).flow_norm ht) (Real.exp_pos _).le) (norm_nonneg _)

theorem FactorBound.scaled_ball (h : FactorBound F A T η) (hs : Inside A V)
    (ht : 0 ≤ T) (hp : 0 < η) (hM : M ∈ scaled V A T η) (hx : Ball F i x) :
    Ball F i (M x) := by
  refine ⟨F.invariant _ i.isLt _ (scaled_in hs ht _ hM) _ hx.1,?_⟩
  obtain ⟨B,hb,rfl⟩ := hM
  intro Y hY
  rw [smul_apply,map_smul,map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp,mul_one]
  exact h.all hs ht hx hb hY

theorem FactorBound.product_ball (h : FactorBound F A T η) (hs : Inside A V)
    (ht : 0 ≤ T) (hp : 0 < η) (w : List (Endom n)) (hw : ∀ M ∈ w, M ∈ scaled V A T η)
    (hx : Ball F i x) : Ball F i (w.prod x) := by
  induction w with
  | nil => exact hx
  | cons M w ih =>
    rw [List.prod_cons]
    exact h.scaled_ball (M := M) (x := w.prod x) hs ht hp (hw M List.mem_cons_self)
      (ih fun N hN => hw N (List.mem_cons_of_mem M hN))

theorem FactorBound.diagonal (h : FactorBound F A T η) (hs : Inside A V)
    (ht : 0 ≤ T) (hp : 0 < η) (hK : Bound F K)
    (w : List (Endom n)) (hw : ∀ M ∈ w, M ∈ scaled V A T η)
    (i : Fin F.r) (x : Space n) (hx : x ∈ F.V (i.val+1)) :
    ‖F.compProj i (w.prod x)‖ ≤ K * ‖x‖ := by
  by_cases e : x = 0
  · simp [e]
  have hc : 0 < K * ‖x‖ := mul_pos (zero_lt_one.trans_le hK.1) (norm_pos_iff.mpr e)
  have hu : Ball F i ((K*‖x‖)⁻¹ • x) := by
    refine ⟨Submodule.smul_mem _ _ hx,fun M hM => ?_⟩
    rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,
      inv_mul_le_iff₀ hc,mul_one]
    exact hK.2 i M hM x hx
  have e' := (h.product_ball hs ht hp w hw hu).2 1 (semigroup V).one_mem
  change ‖F.compProj i (w.prod ((K*‖x‖)⁻¹ • x))‖ ≤ 1 at e'
  rwa [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,
    inv_mul_le_iff₀ hc,mul_one] at e'

theorem FactorBound.polynomial (h : FactorBound F A T η) (hs : Inside A V)
    (ht : 0 ≤ T) (hp : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : List (Endom n), (∀ M ∈ w, M ∈ scaled V A T η) →
      ‖w.prod‖ ≤ C * (1 + (w.length:ℝ))^(F.r-1) := by
  obtain ⟨K,hK⟩ := bound_exists F
  obtain ⟨H,hH,hb⟩ := scaled_bound V A ht η
  have hr := positive_length F
  obtain ⟨C,hC,hc⟩ := F.level_bound hK.1 hH (scaled_in hs ht η) hb
    (h.diagonal hs ht hp hK) (F.r-1) (by omega)
  refine ⟨C,hC,fun w hw => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  exact hc w hw x (by rw [Nat.sub_add_cancel hr,F.last]; trivial)

theorem op_split {B : ℝ → Mat n ℝ} (hB : Hull A B) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ T) (c : ℝ) :
    op c B (s+T) = op c (shift B s) T * op c B s := by
  unfold op
  rw [(hull_cap hB).cocycle hs ht,map_mul,scale_end,← Real.exp_add]
  rw [show -(c*(s+T)) = -(c*T) + -(c*s) by ring]

omit [NeZero l] in
theorem split_word (V : Family l n) {B : ℝ → Mat n ℝ} (hB : Hull A B)
    (ht : 0 ≤ T) (η : ℝ) (k : ℕ) :
    ∃ w : List (Endom n), (∀ M ∈ w, M ∈ scaled V A T η) ∧ w.length = k ∧
      w.prod = (η^k)⁻¹ • op (growth V) B (k*T) := by
  induction k with
  | zero => exact ⟨[],by simp,by simp,by simp [op,(hull_cap hB).flow_zero]⟩
  | succ k ih =>
    have hu : 0 ≤ (k:ℝ)*T := by positivity
    obtain ⟨w,hw,e,f⟩ := ih
    refine ⟨(η⁻¹ • op (growth V) (shift B (k*T)) T) :: w,?_,by simp [e],?_⟩
    · intro M hm
      rcases List.mem_cons.mp hm with rfl|u
      · exact ⟨_,shift_hull hB hu,rfl⟩
      exact hw M u
    rw [List.prod_cons,f,scale_end,Nat.cast_succ,add_mul,one_mul,op_split hB hu ht,
      pow_succ,mul_inv_rev]

omit [NeZero n] [NeZero l] in
theorem poly_limit (C : ℝ) (d : ℕ) (hp : 0 < η) (he : η < 1) :
    Tendsto (fun k : ℕ => C * (1 + (k:ℝ))^d * η^k) atTop (𝓝 0) := by
  have e := (tendsto_pow_const_mul_const_pow_of_lt_one d hp.le he).comp (tendsto_add_atTop_nat 1)
  refine (show Tendsto (fun k : ℕ => (C/η)*(((k+1:ℕ):ℝ)^d * η^(k+1))) atTop (𝓝 0)
    by simpa only [Function.comp_apply,mul_zero] using e.const_mul (C/η)).congr fun k => ?_
  rw [Nat.cast_add,Nat.cast_one,pow_succ,add_comm (k:ℝ)]
  field_simp

variable [NeZero m]

theorem no_strict_bound (F : Flag V) (hs : Inside A V) (ht : 0 < T)
    (hg : growth A = growth V) :
    ¬∃ η, 0 < η ∧ η < 1 ∧ FactorBound F A T η := by
  rintro ⟨η,hp,he,h⟩
  obtain ⟨C,_,hb⟩ := h.polynomial hs ht.le hp
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((poly_limit C (F.r-1) hp he).eventually (gt_mem_nhds zero_lt_one))).exists
  have hkt : 0 < (k:ℝ)*T := by positivity
  let r := C * (1+(k:ℝ))^(F.r-1) * η^k
  have h' : worst A (k*T) ≤ Real.exp (growth V * (k*T)) * r := by
    apply worst_le hkt.le
    intro B hB
    obtain ⟨w,hw,hw',ew⟩ := split_word V (listedHull hB) ht.le η k
    have e := hb w hw
    rw [ew,hw',norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (η^k)⁻¹),op_norm,
      Real.exp_neg,inv_mul_le_iff₀ (pow_pos hp k),inv_mul_le_iff₀ (Real.exp_pos _),
      mul_comm (η^k)] at e
    exact e
  have u := exp_growth_le A hkt
  rw [hg] at u
  exact (mul_lt_of_lt_one_right (Real.exp_pos _) (show r < 1 from hk')).not_ge (u.trans h')

end SwitchingUES.Supplement.Rank
