module

public import SwitchingUES.Proof.PulseLimit

/-! One finite bank works on the entire real clock and the entire unit cube. The parameter is unrestricted in the selection of this bank. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Tensors

variable {n k : ℕ}

def Bounded (a : Data k) := ∀ i, |a i| ≤ 1

def Setup.rate (B : Setup n k) (t : ℝ) (a : Data k) := (B.thrust (angle t) (cx a)).re

def Setup.cost (B : Setup n k) (t : ℝ) (a : Data k) := size (B.position (angle t) (cx a)) 0

def Setup.Small (B : Setup n k) :=
  ∀ t, ∀ a : Data k, Bounded a → B.cost t a < 1/4 ∧
    |B.rate t a - (1 + 2 * a none * Real.sin t ^ (2*n+1))/32| < 1/64

def box (k : ℕ) :=
  Metric.closedBall (0:Phase) 1 ×ˢ Metric.closedBall (0:Data k) 1

theorem box_mem (t : ℝ) {a : Data k} (ha : Bounded a) : (angle t,a) ∈ box k := by
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (_|_) <;> simp only [Phase.angle_c,Phase.angle_s,Complex.norm_real,Real.norm_eq_abs]
    · exact Real.abs_cos_le_one t
    · exact Real.abs_sin_le_one t
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact ha

def meets (B : Setup n k) (q : Phase × Data k) :=
  size (B.position q.1 (cx q.2)) 0 < 1/4 ∧
    |(B.thrust q.1 (cx q.2)).re - (leading n q.1 q.2).re| < 1/64

theorem eventually_meets (hl : large n k) (q : Phase × Data k) :
    ∀ᶠ u : ℕ × Phase × Data k in atTop ×ˢ 𝓝 q, meets (family hl u.1) u.2 := by
  let l : Filter (ℕ × Phase × Data k) := atTop ×ˢ 𝓝 q
  have hm : Tendsto Prod.fst l atTop := tendsto_fst
  have hu : Tendsto Prod.snd l (𝓝 q) := tendsto_snd
  have hp (b) : Tendsto (fun u : ℕ × Phase × Data k => u.2.1 b) l (𝓝 (q.1 b)) :=
    (continuous_apply b).continuousAt.tendsto.comp hu.fst_nhds
  have hc (i) : Tendsto (fun u : ℕ × Phase × Data k => u.2.2 i) l (𝓝 (q.2 i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hu.snd_nhds
  have hr := Limit.force (p := fun u => u.2.1) (c := fun u => u.2.2) hl hm hp hc
  have he : Tendsto (fun u : ℕ × Phase × Data k => leading n u.2.1 u.2.2)
      l (𝓝 (leading n q.1 q.2)) :=
    tendsto_const_nhds.add (((hc none).ofReal.mul_const _).mul ((hp true).pow _))
  have hx (i : Ax n) := Limit.pos (p := fun u => u.2.1) (c := fun u => u.2.2) hl hm hp hc i
  have hd := tendsto_finsetSum Finset.univ (fun i _ =>
    Complex.continuous_normSq.continuousAt.tendsto.comp (hx i))
  have hz := ((Complex.continuous_re.continuousAt.tendsto.comp hr).sub
    (Complex.continuous_re.continuousAt.tendsto.comp he)).abs
  simp only [Function.comp_def,Complex.normSq_zero,Finset.sum_const_zero] at hd
  simp only [Function.comp_def,sub_self,abs_zero] at hz
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    hz.eventually (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with u ha hb
  exact ⟨by simpa only [size,Complex.normSq_zero,add_zero] using ha,hb⟩

theorem leading_re (n : ℕ) (t : ℝ) (a : Data k) :
    (leading n (angle t) a).re = (1 + 2 * a none * Real.sin t ^ (2*n+1))/32 := by
  have e : leading n (angle t) a =
      (((1 + 2 * a none * Real.sin t ^ (2*n+1))/32:ℝ):ℂ) := by
    unfold leading; rw [Phase.angle_s]; push_cast; ring
  rw [e,Complex.ofReal_re]

theorem uniform_choice {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    {P : ℕ → Y → Prop} (h : ∀ y, ∀ᶠ u : ℕ × Y in atTop ×ˢ 𝓝 y, P u.1 u.2) :
    ∃ m, ∀ y ∈ s, P m y := by
  have e : {u : ℕ × Y | P u.1 u.2} ∈ atTop ×ˢ 𝓝ˢ s :=
    hs.mem_prod_nhdsSet_of_forall fun q _ => h q
  obtain ⟨a,ha,b,hb,k⟩ := Filter.mem_prod_iff.mp e
  obtain ⟨m,hm⟩ := Filter.nonempty_of_mem ha
  exact ⟨m,fun y hy => k (show (m,y) ∈ a ×ˢ b from ⟨hm,subset_of_mem_nhdsSet hb hy⟩)⟩

theorem small_of_meets (B : Setup n k) (h : ∀ q ∈ box k, meets B q) : B.Small := by
  intro t a ha
  have e := h _ (box_mem t ha)
  change B.cost t a < 1/4 ∧ |B.rate t a - (leading n (angle t) a).re| < 1/64 at e
  rwa [leading_re] at e

theorem choose_bank (hl : large n k) : ∃ B : Setup n k, B.Small := by
  have compact : IsCompact (box k) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨m,hm⟩ := uniform_choice (P := fun m => meets (family hl m)) compact (eventually_meets hl)
  exact ⟨family hl m,small_of_meets _ hm⟩

end SwitchingUES.Waves
