module

public import SwitchingSupplement.Proof.Quiet

/-! Strict contraction for every positive interval of every essentially countably valued law. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Strict


variable {n : ℕ} {g : Quad n} {A : Family 2 n} {B : ℝ → Mat n ℝ} {loss : State n → ℝ}
    {x : ℝ → State n} {T : ℝ}

theorem ae_somewhere (hT : 0 < T) {p : ℝ → Prop} (h : ∀ᵐ t ∂time, p t) :
    ∃ t ∈ Ioo 0 T, p t := by
  by_contra! bad
  have e : volume (Ioo 0 T) = 0 := measure_mono_null
    (show Ioo 0 T ⊆ {t | ¬(0 ≤ t → p t)} from fun ⦃t⦄ ht hv => bad t ht (hv ht.1.le)) (ae_iff.mp (ae_time.mp h))
  rw [Real.volume_Ioo,sub_zero] at e
  exact (ENNReal.ofReal_pos.mpr hT).ne' e

def NoConstant (g : Quad n) (A : Family 2 n) : Prop :=
  ∀ M ∈ convexHull ℝ (range A), ¬g.Lossless (fun _ => M)

theorem no_unit (h : g.Dissipates A loss) (no : NoConstant g A)
    (hb : Hull A B) (cb : CountablyValued B) (hT : 0 < T)
    (hx : Solves B x) (h1 : ∀ t ∈ Icc 0 T, g.len (x t) = 1) : False := by
  obtain ⟨Z,hz⟩ := zero_space h 0
  obtain ⟨S,hs,hc⟩ := cb
  have hp : ∀ᵐ t ∂time, ∀ M ∈ S, B t = M → x t ∈ Z →
      ∀ k : ℕ, (M^k).mulVec (x t) ∈ Z :=
    (ae_ball_iff hs).mpr fun M _ => powers Z hx M
  obtain ⟨t,ht,hd,hm,hS,he⟩ := ae_somewhere hT
    ((h.derivative hb hx).and (hb.2.and (hc.and hp)))
  have u : HasDerivAt (fun t => g.energy (x t)) 0 t := by
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [← g.sq_len,h1 r (Ioo_subset_Icc_self hr),one_pow]
  have hxZ : x t ∈ Z := (hz _).mpr (by linarith [hd.unique u])
  have ht0 : x t ≠ 0 := fun e => by
    have e' := h1 _ (Ioo_subset_Icc_self ht)
    simp [e] at e'
  have hull : Hull A (fun _ => B t) :=
    ⟨aemeasurable_const,Eventually.of_forall fun _ => hm⟩
  apply no _ hm
  refine (h.lossless_iff hull).mpr ⟨_,Single.expAt_solves _ (x t),?_,fun r _ => ?_⟩
  · simpa
  exact (hz _).mp (exp_mem Z (he _ hS rfl hxZ) r)

variable [NeZero n]

theorem unit_shrinks (h : g.Dissipates A loss) (no : NoConstant g A)
    (hb : Hull A B) (cb : CountablyValued B) (hT : 0 < T)
    (v : State n) (hv : g.len v = 1) : g.len ((flow B T).mulVec v) < 1 := by
  have h0 := hull_cap hb
  have hsol := h0.solves v
  by_contra! ha
  refine no_unit h no hb cb hT hsol ?_
  intro t ht
  apply le_antisymm ((h.contractive.mv hb ht.1 v).trans_eq hv)
  exact ha.trans (h.contractive _ hb _ hsol ht.1 hT.le ht.2)

omit [NeZero n] in
theorem compact_unit (g : Quad n) : IsCompact {v | g.len v = 1} := by
  refine (isCompact_closedBall (0 : State n) 2).of_isClosed_subset
    (isClosed_eq g.continuous continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (sup_le_eucl x).trans ((g.lower x).trans_eq (by rw [show g.len x = 1 from hx,mul_one]))

theorem nonempty_unit (g : Quad n) : {v | g.len v = 1}.Nonempty := by
  have hp := g.positive (show (1 : State n) ≠ 0 from one_ne_zero)
  exact ⟨(g.len 1)⁻¹ • (1 : State n),show g.len _ = 1 by
    rw [g.smul,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']⟩

theorem intervals (h : g.Dissipates A loss) (no : NoConstant g A) :
    StrictOnIntervals A g.len := by
  intro B hb cb a b ha hab
  have hh := shift_hull hb ha
  have c : CountablyValued (shift B a) := by
    obtain ⟨S,hs,hS⟩ := cb
    exact ⟨S,hs,(shift_qmp ha).ae hS⟩
  let M := flow (shift B a) (b-a)
  have cont : Continuous (fun x => g.len (M.mulVec x)) :=
    g.continuous.comp (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨v,hv,max⟩ := (compact_unit g).exists_isMaxOn (nonempty_unit g) cont.continuousOn
  exact ⟨_,(hull_cap hh).transition,_,g.nn _,unit_shrinks h no hh c (sub_pos.mpr hab) v hv,
    g.normalize fun _ hx => max hx⟩

theorem of_periodic (h : g.Dissipates A loss)
    (dec : ∀ B, Hull A B → Periodic B → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η) :
    StrictOnIntervals A g.len := by
  apply intervals h
  rintro M hm ⟨x,hx,h1⟩
  obtain ⟨_,_,_,hη,d⟩ := dec (fun _ => M) ⟨aemeasurable_const,Eventually.of_forall fun _ => hm⟩
    ⟨1,zero_lt_one,Eventually.of_forall fun _ => rfl⟩
  exact no_decay hx zero_lt_one (fun t ht => (h1 t ht).symm.le.trans (g.upper _)) hη d

end SwitchingUES.Supplement.Strict
