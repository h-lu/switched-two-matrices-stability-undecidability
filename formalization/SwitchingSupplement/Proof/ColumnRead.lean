module

public import SwitchingSupplement.Proof.Column

/-! All copies of the base system share the same measurable input. Projecting a nonzero solution exhibits a nonzero silent tensor. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

variable {S : Detector p I J O} {ξ : ℚ} {s ρ : Point p}
  {v : Law} {x : ℝ → Vec (Space p I J)} {T : ℝ → Vec I} {t : ℝ}

structure Solution (S : Detector p I J O) (ξ : ℚ) (s : Point p) (v : Law)
    (x : ℝ → Vec (Space p I J)) : Prop where
  motion : Motion (move S ξ s) v x
  rows : ∀ t, 0 ≤ t → Rows S ξ (x t)
  ne : x 0 ≠ 0

theorem Rows.zero {z : Vec (Space p I J)} (h : Rows S ξ z)
    (hx : z ∘ tx = 0) (hy : ∀ l, z ∘ ty l = 0) (hh : ∀ l, z ∘ th l = 0) : z = 0 := by
  have hp (j) : S.P 0 j = 0 := (S.ratP j).at_zero
  have he (l j) : S.E l 0 j = 0 := (S.ratE l j).at_zero
  funext k
  rcases k with (i|j|⟨⟩)|⟨l,i|i|j|⟨⟩|b⟩
  · exact congrFun hx i
  · change z (px j) = 0
    rw [h.eqPX,hx]
    simp [hp,he]
  · change z zx = 0
    rw [h.eqZX,hx,S.ratZ.at_zero]
  · exact congrFun (hy l) i
  · exact congrFun (hh l) i
  · change z (py l j) = 0
    rw [h.eqPY,hy,hh,he,hp,sub_zero]
  · change z (zy l) = 0
    rw [h.eqZY,hh,S.ratZ.at_zero,neg_zero]
  change z (rr l b) = 0
  rw [h.eqR,hy]
  exact (S.ratR l b).at_zero

namespace Solution
variable (h : Solution S ξ s v x)
include h

theorem Xquiet : S.Quiet v (fun t => x t ∘ tx) :=
  ⟨⟨fun _ => h.motion.ac _,h.motion.der.mono fun _ e i => e (tx i)⟩,fun t ht => (h.rows t ht).quietX⟩

theorem Yquiet (l : Fin p) : S.Quiet v (fun t => x t ∘ ty l) :=
  ⟨⟨fun _ => h.motion.ac _,h.motion.der.mono fun _ e i => e (ty l i)⟩,fun t ht => (h.rows t ht).quietY l⟩

theorem Hquiet (l : Fin p) : S.Quiet v (fun t => x t ∘ th l) :=
  ⟨⟨fun _ => h.motion.ac _,h.motion.der.mono fun _ e i => e (th l i)⟩,fun t ht => (h.rows t ht).quietH l⟩

theorem quiet : ∃ y, S.Quiet v y ∧ y 0 ≠ 0 := by
  by_contra! hb
  exact h.ne ((h.rows 0 le_rfl).zero (hb _ h.Xquiet) (fun l => hb _ (h.Yquiet l))
    (fun l => hb _ (h.Hquiet l)))

end Solution

theorem form_sum {f : Vec J → ℝ} (hf : Form f) {A : Type} [Fintype A] (y : A → Vec J) :
    f (∑ i, y i) = ∑ i, f (y i) := by
  obtain ⟨u,h⟩ := hf
  simp only [h,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem rot (q : ℚ) (b : Bool) : Form (fun u => spin q u b) := by
  cases b
  · exact (Form.mul q (.get true)).neg
  exact .mul q (.get false)

structure Scales (S : Detector p I J O) (ξ : ℚ) (s : Point p) (v : Law)
    (x : ℝ → Vec (Space p I J)) (T : ℝ → Vec I) (a : ℝ) (b c : Point p) : Prop
    extends Solution S ξ s v x where
  A : ∀ t, 0 ≤ t → x t ∘ tx = a • T t
  B : ∀ i t, 0 ≤ t → x t ∘ ty i = b i • T t
  C : ∀ i t, 0 ≤ t → x t ∘ th i = c i • T t

namespace Scales
variable {a : ℝ} {b c : Point p} (h : Scales S ξ s v x T a b c)
include h

theorem px_eq (ht : 0 ≤ t) :
    x t ∘ px = a • S.P (T t) + a • ∑ i, S.E i (T t) := by
  funext j
  change x t (px j) = _
  rw [(h.rows t ht).eqPX,h.A _ ht]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  exact congrArg₂ (· + ·) ((S.ratP j).scale _ _)
    (Finset.sum_congr rfl fun i _ => (S.ratE i j).scale _ _)

theorem zx_eq (ht : 0 ≤ t) : x t zx = a * S.Z (T t) := by
  rw [(h.rows t ht).eqZX,h.A _ ht,S.ratZ.scale]

theorem zy_eq (ht : 0 ≤ t) (i : Fin p) : x t (zy i) = -(c i * S.Z (T t)) := by
  rw [(h.rows t ht).eqZY,h.C _ _ ht,S.ratZ.scale]

theorem r_eq (ht : 0 ≤ t) (i : Fin p) : x t ∘ rr i = b i • S.R i (T t) := by
  funext j
  change x t (rr i j) = _
  rw [(h.rows t ht).eqR,h.B _ _ ht]
  exact (S.ratR i j).scale _ _

theorem first (ht : 0 < t) (hj : S.Jets v T t)
    (hd : DAt x (move S ξ s (v t) (x t)) t) :
    v t * ∑ i, (b i - a) * S.R i (T t) false = 0 := by
  have dz := hd zx
  have hr (i) : x t (rr i false) = b i * S.R i (T t) false := congrFun (h.r_eq ht.le i) _
  change HasDerivAt (fun r => x r zx) (-(v t * S.U.obs (x t ∘ px)) + v t * ∑ i, x t (rr i false)) t at dz
  rw [h.px_eq ht.le,S.U.ratObs.plus,S.U.ratObs.scale,S.U.ratObs.scale,form_sum S.U.ratObs] at dz
  simp only [hr,hj.obs] at dz
  have e : HasDerivAt (fun t => x t zx) (a * -(v t * S.U.obs (S.P (T t)))) t := by
    apply (hj.z.const_mul a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hu using h.zx_eq hu.le
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  linear_combination dz.unique e

theorem second (ht : 0 < t) (hj : S.Jets v T t)
    (hd : DAt x (move S ξ s (v t) (x t)) t) (i : Fin p) :
    (c i - κ ξ s i * a) * (v t * S.Z (T t)) = 0 := by
  have dr := hd (rr i false)
  change HasDerivAt (fun u => x u (rr i false)) (spin (S.freq i) (x t ∘ rr i) false -
    (v t * x t (zy i) + κ ξ s i * v t * x t zx)) t at dr
  have er : spin (S.freq i) (b i • S.R i (T t)) false = b i * spin (S.freq i) (S.R i (T t)) false :=
    (rot _ _).scale _ _
  rw [h.r_eq ht.le,h.zy_eq ht.le,h.zx_eq ht.le,er] at dr
  have e : HasDerivAt (fun t => x t (rr i false)) (b i * spin (S.freq i) (S.R i (T t)) false) t := by
    apply ((hj.r i false).const_mul _).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with r hu using congrFun (h.r_eq hu.le i) _
  linear_combination dr.unique e

end Scales


theorem Solution.matching {K : Set (Point p)} (h : Solution S ξ s v x)
    (he : S.Exact K) (hv : Control v) :
    ¬ Repeats v ∧ x 0 (tx S.key) ≠ 0 ∧ (ξ ≠ 0 → s ∈ K) := by
  obtain ⟨y,hy,hn⟩ := h.quiet
  obtain ⟨nr,ρ,hρ,T,hg⟩ := he.recover _ hv _ hy hn
  obtain ⟨a,ha⟩ := hg.spans _ h.Xquiet
  choose b hb using fun i => hg.spans _ (h.Yquiet i)
  choose c hc using fun i => hg.spans _ (h.Hquiet i)
  have hscale : Scales S ξ s v x T a b c := ⟨h,ha,hb,hc⟩
  have hab (i) : b i = a := by
    apply sub_eq_zero.mp
    apply hg.distinct (fun j => b j - a) _ i
    filter_upwards [ae_time_pos,hg.jets,h.motion.der] with t ht hj hd using
      hscale.first ht hj hd
  have hca (i) : c i = κ ξ s i * a := by
    by_contra e
    apply hg.movingZ
    filter_upwards [ae_time_pos,hg.jets,h.motion.der] with t ht hj hd
    exact (mul_eq_zero.mp (hscale.second ht hj hd i)).resolve_left (sub_ne_zero.mpr e)
  have an : a ≠ 0 := by
    intro e
    apply h.ne
    apply (h.rows _ le_rfl).zero
    · rw [ha _ le_rfl,e,zero_smul]
    · intro i; rw [hb _ _ le_rfl,hab,e,zero_smul]
    intro i; rw [hc _ _ le_rfl,hca,e,mul_zero,zero_smul]
  refine ⟨nr,?_,fun hp => ?_⟩
  · have e := congrFun (ha 0 le_rfl) S.key
    simpa [Function.comp_apply,hg.key] using e.trans_ne
      (show (a • T 0) S.key ≠ 0 by simpa [hg.key] using an)
  suffices s = ρ by rwa [this]
  funext i
  obtain ⟨t,ht,hne⟩ := hg.detect
  have e := (h.rows t ht).readout i
  rw [hc _ _ ht,hb _ _ ht,S.rat₀.scale,S.rat₀.scale,(S.ratD i).scale,hg.readout _ ht i,
    hca,hab,κ] at e
  apply mul_left_cancel₀ (show (ξ:ℝ) ≠ 0 by exact_mod_cast hp)
  apply mul_right_cancel₀ an
  apply mul_right_cancel₀ hne
  linear_combination e

end SwitchingUES.Supplement.Column
