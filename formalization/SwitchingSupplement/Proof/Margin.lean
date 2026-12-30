module

public import SwitchingSupplement.Proof.Evaluation

public import SwitchingSupplement.Proof.Strict

/-! Compactness of the fixed-parameter hulls and a strictly uniform spectral margin. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


open Single

variable {p m n : ℕ}

theorem decay_hurwitz [NeZero n] (M : Mat n ℝ) {C η : ℝ}
    (hC : 0 < C) (hη : 0 < η) (h : Decay (fun _ => M) C η) : Hurwitz M := by
  rw [hurwitz_iff,← single_growth,← ues_iff]
  obtain ⟨Φ,hΦ,he⟩ := h
  refine ⟨C,η,hC,hη,fun B hb => ⟨_,(listed_cap hb).transition,fun t ht => ?_⟩⟩
  have hl := listed_const (alone M) 0
  apply le_trans _ (he t ht)
  rw [(listed_cap hl).flow_eq hΦ ht,single_flow hb ht,single_flow hl ht]

theorem eig_closed (n : ℕ) : IsClosed {z : Mat n ℝ × ℂ | z.2 ∈ eig z.1} := by
  have eq : {z : Mat n ℝ × ℂ | z.2 ∈ eig z.1} =
      {z | ((algebraMap ℂ (CMat n)) z.2 - z.1.map Complex.ofReal).det = 0} := by
    ext
    simp [eig, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  rw [eq]
  apply isClosed_eq _ continuous_const
  apply Continuous.matrix_det
  exact ((continuous_algebraMap ℂ (CMat n)).comp continuous_snd).sub
    (continuous_fst.matrix_map Complex.continuous_ofReal)

theorem spectral_margin {K : Set (Mat n ℝ)} (compact : IsCompact K)
    (h : ∀ M ∈ K, Hurwitz M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M ∈ K, ∀ z : ℂ, Root M z → z.re ≤ -δ := by
  let T := {w : Mat n ℝ × ℂ | w.1 ∈ K ∧ w.2 ∈ eig w.1}
  have ht : IsCompact T := by
    obtain ⟨R,hr⟩ := compact.exists_bound_of_continuousOn continuousOn_id
    have e : T = (K ×ˢ Metric.closedBall 0 R) ∩ {z : Mat n ℝ × ℂ | z.2 ∈ eig z.1} := by
      ext z
      exact ⟨fun a => ⟨⟨a.1,by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (eig_bound a.2).trans ((gelfandRadius_le_norm _).trans (hr _ a.1))⟩,a.2⟩,
          fun a => ⟨a.1.1,a.2⟩⟩
    rw [e]
    exact (compact.prod (isCompact_closedBall _ _)).inter_right (eig_closed n)
  have mem (M) (hm : M ∈ K) (z : ℂ) (hz : Root M z) : (M,z) ∈ T :=
    ⟨hm, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩
  by_cases hn : T.Nonempty
  · obtain ⟨w,hw,hm⟩ := ht.exists_isMaxOn hn (Complex.continuous_re.comp continuous_snd).continuousOn
    exact ⟨-w.2.re,neg_pos.mpr (h _ hw.1 _ hw.2),fun M a z b =>
      (hm (mem M a z b)).trans_eq (neg_neg _).symm⟩
  exact ⟨1,zero_lt_one,fun M a z b => (hn ⟨_,mem M a z b⟩).elim⟩

def Pair.hulls (P : Pair p) : Set (Mat P.order ℝ) :=
  {M | ∃ s ∈ cube p, M ∈ convexHull ℝ (range (P.eval s))}

theorem Pair.compact_hulls (P : Pair p) : IsCompact P.hulls := by
  let f := fun z : Point p × ℝ => (1-z.2) • P.eval z.1 0 + z.2 • P.eval z.1 1
  have e : P.hulls = f '' (cube p ×ˢ Icc (0:ℝ) 1) := by
    ext M
    constructor
    · rintro ⟨s,hs,h⟩
      rw [segment_two] at h
      obtain ⟨u,hu,rfl⟩ := h
      exact ⟨(s,u),⟨hs,hu⟩,rfl⟩
    rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    exact ⟨s,hs,by rw [segment_two]; exact ⟨u,hu,rfl⟩⟩
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image (((continuous_const.sub continuous_snd).smul
    ((P.cont 0).comp continuous_fst)).add
    (continuous_snd.smul ((P.cont 1).comp continuous_fst)))

def PeriodicStable (P : Pair p) : Prop :=
  ∀ s ∈ cube p, ∀ B, Hull (P.eval s) B → Periodic B →
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η

theorem PeriodicStable.margin {P : Pair p} (h : PeriodicStable P) : UniformHurwitz P := by
  let : NeZero P.order := ⟨P.positive.ne'⟩
  have e : ∀ M ∈ P.hulls, Hurwitz M := by
    rintro M ⟨s,hs,hm⟩
    obtain ⟨_,_,hC,hη,hd⟩ := h _ hs (fun _ => M)
      ⟨aemeasurable_const,Eventually.of_forall fun _ => hm⟩
      ⟨1,zero_lt_one,Eventually.of_forall fun _ => rfl⟩
    exact decay_hurwitz M hC hη hd
  obtain ⟨δ,hδ,hb⟩ := spectral_margin P.compact_hulls e
  exact ⟨δ,hδ,fun s hs M hm => hb M ⟨s,hs,hm⟩⟩

theorem realize_of_bounds {P : Pair p} {K : Set (Point p)}
    (eq : ∀ s ∈ cube p, ¬ UES (P.eval s) ↔ s ∈ K)
    (bd : BoundedOnCube P) (per : PeriodicStable P) : Realizes P K := by
  let : NeZero P.order := ⟨P.positive.ne'⟩
  refine ⟨?_,bd,per.margin,per⟩
  intro s hs
  have le : growth (P.eval s) ≤ 0 := by
    obtain ⟨C,hC,h⟩ := bd
    apply growth_of_bound hC
    intro t ht
    rw [zero_mul,Real.exp_zero,mul_one]
    apply worst_le ht
    intro B hb
    obtain ⟨Φ,hΦ,b⟩ := h _ hs B (listedHull hb) 0 le_rfl
    simp only [add_zero] at hΦ
    simpa only [(listed_cap hb).flow_eq hΦ ht] using b t ht
  refine ⟨_,has_growth _,le,?_,ues_iff _⟩
  rw [← eq _ hs,ues_iff,not_lt]
  exact ⟨fun e => e.ge,le_antisymm le⟩

end SwitchingUES.Supplement
