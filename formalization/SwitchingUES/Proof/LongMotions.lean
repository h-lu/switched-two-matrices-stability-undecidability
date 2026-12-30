module

public import SwitchingUES.Proof.Metric

/-! From failure of exponential decay to almost norm-preserving motions on long intervals. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp log)
namespace Quad

variable {g : Quad n} [NeZero n] {S : (ℝ → Mat n ℝ) → Prop} {p c : ℝ}

def StableOn (S : (ℝ → Mat n ℝ) → Prop) :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ X, S X → Decay X C η

def ClosedAt (S : (ℝ → Mat n ℝ) → Prop) (p : ℝ) :=
  ∀ X, S X → ∃ Y, S Y ∧ shift X p =ᵐ[time] Y

theorem stable_blocks (h : g.Contractive A) (hs : ∀ X, S X → Hull A X)
    (hp : 0 < p) (hshift : ClosedAt S p) (hc : 0 < c) (hc' : c < 1)
    (hd : ∀ X, S X → ∀ v, g.len v = 1 → g.len ((flow X p).mulVec v) ≤ c) :
    StableOn S := by
  let η := -log c / p
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hc hc')) hp
  let C := exp (η*p)
  have hC : 0 < C := Real.exp_pos _
  have hcη : exp (-η*p) = c := by
    rw [neg_mul,show η*p = -log c from div_mul_cancel₀ _ hp.ne',neg_neg,Real.exp_log hc]
  refine ⟨2*C,η,by positivity,hη,fun X hx =>
    ⟨_,(hull_cap (hs X hx)).transition,fun t ht => ?_⟩⟩
  rw [mul_assoc]
  apply g.bound (by positivity)
  obtain ⟨k,r,hr,hrp,rfl⟩ := split_time ht hp
  clear ht
  induction k generalizing X with
  | zero =>
    intro v
    rw [Nat.cast_zero,zero_mul,zero_add]
    refine (h.mv (hs X hx) hr v).trans (le_mul_of_one_le_left (g.nn _) ?_)
    unfold C
    rw [← Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  | succ k ih =>
    obtain ⟨Y,hy,he⟩ := hshift X hx
    have hk : 0 ≤ (k:ℝ)*p+r := by positivity
    have hf := hull_cap (hs X hx)
    have hfg := (hf.translated hp.le).ae_eq (hull_cap (hs Y hy)) hk he
    intro v
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ p,add_assoc,hf.cocycle hp.le hk,
      hfg,← Matrix.mulVec_mulVec,mul_add (-η) p,Real.exp_add,hcη]
    exact (ih Y hy _).trans ((mul_le_mul_of_nonneg_left
      (g.normalize (hd X hx) v) (mul_pos hC (Real.exp_pos _)).le).trans_eq (by ring))

def level (j : ℕ) : ℝ := 1 - 1 / ((j:ℝ)+2)

def horizon (p : ℝ) (j : ℕ) := ((j+1 : ℕ):ℝ)*p

theorem level_range (j : ℕ) : 0 < level j ∧ level j < 1 := by
  unfold level
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  exact sub_lt_self _ (by positivity)

theorem level_limit : Tendsto level tailFilter (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+2) tailFilter atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).mono_left tail_le
  have b : Tendsto (fun j : ℕ => 1 / ((j:ℝ)+2)) tailFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  simpa only [sub_zero] using! b.const_sub 1

theorem horizon_limit (hp : 0 < p) : Tendsto (horizon p) tailFilter atTop :=
  ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hp).mono_left
    tail_le

theorem long_motions (h : g.Contractive A) (hs : ∀ X, S X → Hull A X)
    (hp : 0 < p) (hshift : ∀ j, ClosedAt S (horizon p j)) (hn : ¬ StableOn S) :
    ∃ (F : ℕ → ℝ → Mat n ℝ) (v : ℕ → State n),
      (∀ j, S (F j)) ∧ (∀ j, g.len (v j) = 1) ∧
      ∀ t, 0 ≤ t → Tendsto (fun j => g.len ((flow (F j) t).mulVec (v j))) tailFilter (𝓝 1) := by
  have ex (j : ℕ) : ∃ X, S X ∧ ∃ v, g.len v = 1 ∧ level j <
      g.len ((flow X (horizon p j)).mulVec v) := by
    by_contra! f
    exact hn (stable_blocks h hs (by unfold horizon; positivity) (hshift j)
      (level_range j).1 (level_range j).2 f)
  choose F hf v hv he using ex
  refine ⟨F,v,hf,hv,fun t ht =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' level_limit tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [(horizon_limit hp).eventually (eventually_ge_atTop t)] with j hj
    have hu := hs _ (hf j)
    have hu' := h _ hu _ ((hull_cap hu).solves (v j))
      (show t ∈ Ici 0 from ht) (show horizon p j ∈ Ici 0 from ht.trans hj) hj
    exact (he j).le.trans hu'
  exact .of_forall fun j => (h.mv (hs _ (hf j)) ht _).trans_eq (hv j)

omit [NeZero n] in
theorem tendsto_action {M : ℕ → Mat n ℝ} {Z : Mat n ℝ} {v : ℕ → State n} {w : State n}
    (hm : Tendsto M tailFilter (𝓝 Z)) (hv : Tendsto v tailFilter (𝓝 w)) :
    Tendsto (fun i => (M i).mulVec (v i)) tailFilter (𝓝 (Z.mulVec w)) := by
  have c : Continuous (fun z : Mat n ℝ × State n => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (c.tendsto (Z,w)).comp (hm.prodMk_nhds hv)

theorem lossless_limit {F : ℕ → ℝ → Mat n ℝ} {v : ℕ → State n}
    (hb : Hull A B) (hv : ∀ j, g.len (v j) = 1)
    (hf : ∀ t, 0 ≤ t → Tendsto (fun j => flow (F j) t) tailFilter (𝓝 (flow B t)))
    (he : ∀ t, 0 ≤ t → Tendsto (fun j => g.len ((flow (F j) t).mulVec (v j)))
        tailFilter (𝓝 1)) :
    g.Lossless B := by
  obtain ⟨w,hw⟩ := tail_limit v (r := 2) fun j => (sup_le_eucl _).trans
    ((g.lower _).trans_eq (by rw [hv j,mul_one]))
  refine ⟨_,(hull_cap hb).solves w,fun t ht => ?_⟩
  have h := tendsto_action (hf t ht) hw
  exact tendsto_nhds_unique ((g.continuous.tendsto _).comp h) (he t ht)

theorem contact_of_failure (h : g.Contractive A) (hn : ¬UES A) : g.Contact A := by
  have s : ∀ j, ClosedAt (Listed A) (horizon 1 j) :=
    fun j _ e => ⟨_,shift_listed e (by unfold horizon; positivity : 0 ≤ horizon 1 j),
      EventuallyEq.rfl⟩
  obtain ⟨F,v,hf,hv,he⟩ := long_motions h (fun _ => listedHull) one_pos s hn
  obtain ⟨B,hb,hl⟩ := compact_flow (fun i => listedHull (hf i))
  exact ⟨B,hb,lossless_limit hb hv hl he⟩

omit [NeZero n] in
theorem period_shift (hp : 0 < p) (h : shift B p =ᵐ[time] B) (k : ℕ) :
    shift B (k*p) =ᵐ[time] B := by
  induction k with
  | zero => exact .of_forall fun r => by simp [shift]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← shift_shift]
    exact EventuallyEq.trans (g := shift B p) ((shift_qmp hp.le).ae ih) h

theorem periodic_decay (h : g.Contractive A) (hb : Hull A B) (hp : Periodic B)
    (hne : ¬g.Lossless B) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η := by
  obtain ⟨p,hp,e⟩ := hp
  let S : (ℝ → Mat n ℝ) → Prop := fun X => X = B
  have hs : ∀ X, S X → Hull A X := fun X hX => (show X = B from hX).symm ▸ hb
  have s : ∀ j, ClosedAt S (horizon p j) := by
    rintro j X (hX : X = B)
    subst X
    exact ⟨B,rfl,period_shift hp e _⟩
  suffices StableOn S by
    obtain ⟨C,η,hc,hη,d⟩ := this
    exact ⟨C,η,hc,hη,d _ rfl⟩
  by_contra hn
  obtain ⟨F,v,hf,hv,he⟩ := long_motions h hs hp s hn
  apply hne
  refine lossless_limit hb hv ?_ he
  intro t _
  exact tendsto_const_nhds.congr fun j =>
    congrArg (fun X => flow X t) (show F j = B from hf j).symm

end Quad
end SwitchingUES
