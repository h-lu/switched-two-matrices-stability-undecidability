module

public import SwitchingUES.Proof.LongMotions
public import SwitchingUES.Proof.Density
public import SwitchingUES.Proof.Join

/-! A single listed law with a positive lower bound at every time. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

theorem no_decay {x : ℝ → State n} {δ C η : ℝ} (h : Solves B x)
    (hδ : 0 < δ) (hx : ∀ t, 0 ≤ t → δ ≤ eucl (x t)) (hη : 0 < η) (hc : Decay B C η) :
    False := by
  obtain ⟨X,hX,he⟩ := hc
  have hn : Tendsto (fun t : ℝ => C * Real.exp (-η*t) * eucl (x 0)) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
    simpa using (e.const_mul C).mul_const (eucl (x 0))
  apply hδ.not_ge
  apply ge_of_tendsto hn
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h' := hx t ht
  rw [hX.2.2 _ h t ht] at h'
  exact h'.trans ((eucl_mv _ _).trans (mul_le_mul_of_nonneg_right (he t ht) (norm_nonneg _)))

namespace Quad

variable {P : Family 2 n} {g : Quad n} [NeZero n]

private def err (j : ℕ) : ℝ := (1/16) * (1/2:ℝ)^j
private def budget (j : ℕ) : ℝ := (1/4) * (1 - (1/2:ℝ)^j)

omit [NeZero n] in
private theorem estimate {M N : Mat n ℝ} {u v : State n} {j : ℕ}
    (h : ‖M - N‖ ≤ err j) (hu : g.len u = 1) (he : g.len (u-v) ≤ budget j)
    (hn : ∀ w, g.len (N.mulVec w) ≤ g.len w) :
    g.len (M.mulVec u - N.mulVec v) ≤ budget (j+1) := by
  rw [show M.mulVec u - N.mulVec v = (M-N).mulVec u + N.mulVec (u-v) by
    rw [Matrix.sub_mulVec,Matrix.mulVec_sub,sub_add_sub_cancel] ]
  have hu' : eucl u ≤ 2 := (g.lower _).trans (by rw [hu,mul_one])
  have hc : g.len ((M-N).mulVec u) ≤ err j * 2 :=
    (g.upper _).trans ((eucl_mv _ _).trans
      (mul_le_mul h hu' (norm_nonneg _) (by unfold err; positivity)))
  refine (g.triangle _ _).trans ((add_le_add hc ((hn _).trans he)).trans_eq ?_)
  unfold budget err
  rw [pow_succ]
  ring

theorem Contact.listed (h : g.Contractive P) (hc : g.Contact P) :
    ∃ D, Listed P D ∧ LocalHolds P D ∧ ∃ y, Solves D y ∧
      ∀ t : ℝ, 0 ≤ t → 3/4 ≤ eucl (y t) := by
  obtain ⟨B,hb,x,hx,unit⟩ := hc
  have hf := hull_cap hb
  choose F hF hT he using fun j : ℕ =>
    density (shift_hull hb (Nat.cast_nonneg j)) zero_lt_one
      (show 0 < err j by unfold err; positivity)
  let D := joinLaw F
  have hd : Listed P D := join_listed hF
  let y (t : ℝ) := (flow D t).mulVec (x 0)
  have hy : Solves D y := (listed_cap hd).solves _
  have e (j : ℕ) : g.len (x j - y j) ≤ budget j := by
    induction j with
    | zero => simp [y,(listed_cap hd).flow_zero,budget]
    | succ j ih =>
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have u : x (↑j+1) = (flow (shift B j) 1).mulVec (x j) := by
        rw [hf.transition.2.2 x hx _ (add_nonneg hj zero_le_one),
          hf.cocycle hj zero_le_one,← Matrix.mulVec_mulVec,← hf.transition.2.2 x hx _ hj]
      have w : y (↑j+1) = (flow (F j) 1).mulVec (y j) := by
        unfold y D
        rw [join_step hF,Matrix.mulVec_mulVec]
      rw [Nat.cast_succ,u,w]
      exact estimate (he j) (unit _ hj) ih (h.mv (listedHull (hF j)) zero_le_one)
  refine ⟨D,hd,join_holds hT,y,hy,fun t ht => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt t
  have h1 := h _ (listedHull hd) _ hy (show t ∈ Ici 0 from ht) (ht.trans hj.le) hj.le
  have h2 := g.triangle (x j - y j) (y j)
  rw [sub_add_cancel,unit _ (ht.trans hj.le)] at h2
  have h3 := e j
  unfold budget at h3
  have h4 : 0 ≤ (1/2:ℝ)^j := by positivity
  change g.len (y j) ≤ g.len (y t) at h1
  linarith [g.upper (y t)]

theorem ues_iff_no_contact (h : g.Contractive P) : UES P ↔ ¬g.Contact P := by
  refine ⟨?_,fun hn => Classical.byContradiction fun e => hn (contact_of_failure h e)⟩
  rintro ⟨C,η,_,hη,d⟩ hc
  obtain ⟨D,hd,_,y,hy,e⟩ := hc.listed h
  exact no_decay hy (by norm_num : (0:ℝ) < 3/4) e hη (d D hd)

theorem witness (h : g.Contractive P) (hn : ¬UES P)
    (hp : ∀ B, Hull P B → Periodic B → ¬g.Lossless B) : Witness P := by
  obtain ⟨D,hd,hT,y,hy,e⟩ := (contact_of_failure h hn).listed h
  have hb := listedHull hd
  refine ⟨D,hd,hT,?_,y,hy,3/4,by norm_num,fun t ht => by rw [← eucl_eq]; exact e _ ht⟩
  intro per
  obtain ⟨C,η,_,hη,hc⟩ := periodic_decay h hb per (hp _ hb per)
  exact no_decay hy (by norm_num : (0:ℝ) < 3/4) e hη hc

end Quad
end SwitchingUES
