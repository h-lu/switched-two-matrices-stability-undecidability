module

public import SwitchingUES.Proof.MovingSpan

/-! Local coefficients of the observed pulse and its variations. The same independently forced columns handle the two cases. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

variable {n k : ℕ}

theorem smooth_ev (f : Series) : ContDiff ℝ 1 (fun t => ev t f) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (deriv_ev f t).differentiableAt,by
    rw [show deriv (fun t => ev t f) = fun t => ev t (D f) from funext fun _ => (deriv_ev _ _).deriv]
    exact cont_ev _⟩

theorem CReg.signal (f : Series) : CReg (fun t => ev t f) :=
  fun _ _ => (smooth_ev f).contDiffOn.absolutelyContinuousOnInterval

theorem bank_driven (U : Bank n) (f : Series) : Driven U (fun r => U.state (jets r f)) := by
  refine ⟨fun i => ?_,Eventually.of_forall fun t => ⟨U.force (jets t f), fun i => ?_⟩⟩
  · change CReg (fun r => U.coord i (jets r f))
    simp only [jet_symbol]
    exact CReg.signal _
  · rw [← U.driven]; exact state_der U _ _ _

namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}

theorem M_driven (p : Phase) (i : Slot k) :
    Driven B.U (fun t a => B.M (p.move t) a i) := by
  simp only [M,Matrix.of_apply,Bank.at_move]
  exact bank_driven _ _

theorem G_driven (p : Phase) : Driven B.U (fun t => B.G (p.move t)) := by
  simp only [G_move]; exact bank_driven _ _

theorem speed_driven (p : Phase) (a : Slot k → ℂ) :
    Driven B.U (fun t => B.speed (p.move t) a) := by
  simp only [speed_move]; exact bank_driven _ _

theorem in_span (hp : p.circle) (ht : 0 < t) (hw : p.move t true ≠ 0)
    (hx : Driven B.U x)
    (h : ∀ᶠ r in 𝓝 t, ∃ a, x r = (B.M (p.move r)).mulVec a) :
    ∃ a, ∀ᶠ r in 𝓝 t, x r = (B.M (p.move r)).mulVec a := by
  refine locally_fixed (M := fun r => B.M (p.move r)) ht hx (B.M_driven p) ?_ h
  filter_upwards [(p.cont true).continuousAt.eventually_ne hw] with r hr
  exact B.independent _ (hp.move r) hr

def Fits (p : Phase) (x : PathP n) :=
  ∀ r : ℝ, 0 < r → p.move r true ≠ 0 → ∃ a, x r = B.position (p.move r) a

theorem read (hp : p.circle) (ht : 0 < t) (hw : p.move t true ≠ 0)
    (hx : Driven B.U x) (h : B.Fits p x) :
    ∃ a, ∀ᶠ r in 𝓝 t, x r = B.position (p.move r) a := by
  have k := hx.sub (B.G_driven p)
  have e : ∀ᶠ r in 𝓝 t, ∃ a, x r - B.G (p.move r) = (B.M (p.move r)).mulVec a := by
    filter_upwards [lt_mem_nhds ht,(p.cont true).continuousAt.eventually_ne hw] with r hr he
    obtain ⟨a,ha⟩ := h r hr he
    exact ⟨a,by rw [ha,position,add_sub_cancel_left]⟩
  obtain ⟨a,ha⟩ := B.in_span hp ht hw k e
  exact ⟨a,ha.mono fun r hr => sub_eq_iff_eq_add'.mp hr⟩

theorem signal {a : Slot k → ℂ} (ht : 0 < t)
    (hx : Flight B.U v x z) (he : ∀ᶠ r in 𝓝 t, x r = B.position (p.move r) a) :
    Signal B.U v t x z (B.S.pulse n p a) := by
  refine ⟨ht,hx,by rw [B.span]; exact B.S.band B.big p _,?_⟩
  simpa only [pos_move] using he

theorem compare (hp : p.circle) (hq : q.circle) (hx : Flight B.U v x z)
    (hy : Flight B.U v y w) (hf : B.Fits p x) (hg : B.Fits q y) :
    (q = p ∨ q = -p) ∧ ∀ r, 0 ≤ r → x r = y r ∧ z r = w r := by
  obtain ⟨t,ht,hw,hv⟩ := hp.both hq
  obtain ⟨a,ha⟩ := B.read hp ht hw hx.driven hf
  obtain ⟨b,hb⟩ := B.read hq ht hv hy.driven hg
  have h := B.signal ht hx ha
  have e := B.signal ht hy hb
  have r := B.S.pilot B.big hp a
  have u := B.S.pilot B.big hq b
  exact ⟨hp.of_same hq (r.relation u h e),r.compare u h e⟩

theorem at_zero (hp : p.circle) (hx : Flight B.U v x z)
    (he : energy (x 0) (z 0) = 0)
    (h : ∀ r : ℝ, 0 < r → p.move r true ≠ 0 → ∃ a, x r = (B.M (p.move r)).mulVec a) :
    x 0 = 0 ∧ z 0 = 0 := by
  obtain ⟨t,ht,hw⟩ := hp.regular (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have e := (lt_mem_nhds ht).and ((p.cont true).continuousAt.eventually_ne hw)
  obtain ⟨a,ha⟩ := B.in_span hp ht hw hx.driven (e.mono fun r u => h r u.1 u.2)
  have s : Signal B.U v t x z (combine a (B.S.column n p)) :=
    ⟨ht,hx,(B.S.low B.big a p).mono (by rw [B.span]; unfold bandSize; omega),
      by simpa only [M_move] using ha⟩
  exact s.isotropic (B.S.mean hp a n) he

end Setup
end SwitchingUES.Waves
