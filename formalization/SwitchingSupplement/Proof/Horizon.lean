module

public import SwitchingSupplement.Proof.Gap

/-! Existence of strict integer horizons and exclusion by lossless hull arcs. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Cutoff


open Nat.Partrec (Code)
variable {L : Line} {q : ℚ}

theorem unitInterval (hq : InteriorDyadic q) : (q:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨by exact_mod_cast hq.1.le,by exact_mod_cast hq.2.1.le⟩

theorem horizon_ex (hs : StableInput L q) : (horizons L q).Nonempty := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  let g := L.quad q (unitInterval hs.1)
  obtain ⟨C,η,hC,hη,dec⟩ := hs.2
  have h : Tendsto (fun n : ℕ => C * Real.exp (-η*(n:ℝ)) * 2) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    simpa using (e.const_mul C).mul_const 2
  obtain ⟨n,hn,b⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  let A := L.pair (q:ℝ)
  have ne : (unitImages L q n).Nonempty := by
    let v : State L.order := 1
    have hv : 0 < g.len v := g.positive one_ne_zero
    exact ⟨_,_,_,(g.len v)⁻¹ • v,listed_const A 0,
      (hull_cap (listedHull (listed_const A 0))).transition,
      show g.len _ = 1 by rw [g.smul,abs_of_pos (by positivity),inv_mul_cancel₀ hv.ne'],rfl⟩
  have ub : ∀ y ∈ unitImages L q n, y ≤ C * Real.exp (-η*(n:ℝ)) * 2 := by
    rintro _ ⟨B,Φ,x,hb,ht,hx,rfl⟩
    obtain ⟨Ψ,hψ,e⟩ := dec _ hb
    have cf := hull_cap (listedHull hb)
    have eq : Φ n = Ψ n := (cf.flow_eq ht (by positivity)).trans (cf.flow_eq hψ (by positivity)).symm
    rw [eq]
    change g.len x = 1 at hx
    apply (g.upper _).trans
    apply (eucl_mv _ _).trans
    exact mul_le_mul (e n (by positivity)) (by linarith [g.lower x]) (norm_nonneg _) (by positivity)
  exact ⟨n,hn,ne,⟨_,ub⟩,(csSup_le ne ub).trans_lt b⟩

/-- The same initial state at every time up to the given bound. -/
def Arc (L : Line) (q : ℚ) (N : ℕ) : Prop :=
  ∃ B, Hull (L.pair (q:ℝ)) B ∧ ∃ v, L.normAt q v = 1 ∧
    ∀ t ∈ Icc (0:ℝ) (N:ℝ), L.normAt q ((flow B t).mulVec v) = 1

theorem arc_excludes {N : ℕ} (hq : InteriorDyadic q) (a : Arc L q N) :
    ∀ k ∈ horizons L q, N < k := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  let g := L.quad q (unitInterval hq)
  obtain ⟨B,hb,x,hx,h⟩ := a
  change g.len x = 1 at hx
  rintro k ⟨hk,_,bd,lt⟩
  by_contra! hk'
  let r := sSup (unitImages L q k)
  have he : 0 < (1 - r)/4 := by exact div_pos (sub_pos.mpr lt) (by norm_num)
  obtain ⟨D,hd,_,e⟩ := SwitchingUES.density hb (show 0 < (k:ℝ) by positivity) he
  have hd' : g.len ((flow D k).mulVec x) ≤ r :=
    le_csSup bd ⟨D,_,x,hd,(hull_cap (listedHull hd)).transition,hx,rfl⟩
  have hb' : g.len ((flow B k).mulVec x) = 1 := h k ⟨by positivity,by exact_mod_cast hk'⟩
  have d : g.len (((flow B k - flow D k)).mulVec x) ≤ (1-r)/4 * 2 := by
    apply (g.upper _).trans
    apply (eucl_mv _ _).trans
    exact mul_le_mul e (by linarith [g.lower x]) (norm_nonneg _) he.le
  rw [Matrix.sub_mulVec] at d
  have t := g.triangle ((flow B k).mulVec x - (flow D k).mulVec x) ((flow D k).mulVec x)
  rw [sub_add_cancel] at t
  change r < 1 at lt
  linarith

theorem noHorizon (h : LineOfA L) (P : Code × ℕ → Prop) (r : REPred P)
    (yes : ∀ c : Code, ¬ (c.eval 0).Dom → ∀ n, P (c,n))
    (sound : ∀ c n, P (c,n) → Arc L (center c) n) : NoUpperBound L (horizons L) :=
  unbounded h (fun _ => horizon_ex) P r yes fun c n a =>
    arc_excludes (h.2.2.1.2.2 (c,0)).1 (sound c n a)

end SwitchingUES.Supplement.Cutoff
