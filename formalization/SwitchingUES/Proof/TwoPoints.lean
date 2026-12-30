module

public import SwitchingUES.Proof.Display

/-! Both normalized real arrays satisfy all rays. Detection is by a sum of two real squares with one selected nonzero at a quarter-turn. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors MvPolynomial
variable {n k : ℕ}

theorem angle_real (t : ℝ) : reflect (angle t) = angle t := Phase.star_angle _

theorem cx_panel {x : Ax n → ℂ} {z : ℂ} {p : Phase}
    (hx : cx (reVec x) = x) (hz : (z.re:ℂ) = z) (hp : reflect p = p) :
    cx (reVec (showAt x z p)) = showAt x z p := by
  have he : ∀ j, conj (x j) = x j :=
    fun j => Complex.conj_eq_iff_re.mpr (congrFun hx j)
  have ef : ∀ b, conj (p b) = p b := fun b => congrFun hp b
  have eg := Complex.conj_eq_iff_re.mpr hz
  apply real_vec
  funext ⟨i,j⟩
  rcases i with _|(_|i) <;> cases j <;> simp [reflect,showAt,panel,square,lhs,rhs,he,ef,eg]

theorem cx_minus (t : ℝ) : reflect (-angle t) = -angle t := by
  rw [← Phase.angle_pi]; exact angle_real _

theorem flip_re (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    Flip signs (reVec (showAt x z p)) (reVec (showAt x z (-p))) := by
  intro i
  simp only [reVec,signs_flip,complexSigns]
  rcases i with ⟨i,_|b⟩ <;> simp [signs]

namespace Setup
variable {B : Setup n k} {E : EdgeSystem k} {v : Law}
    {x : PathP n} {z : Trace} {a t s : ℝ} {r : Selector n k}

theorem ray_of {u : Vec (GridIx n)} {p : Phase} {w : ℂ} {y : Ax n → ℂ} {c : Data k}
    (hu : cx u = showAt y w p) (hp : p.circle) (he : energy y w = 1) (hc : Valid E c)
    (hy : y = B.position p (cx c)) : Ray (B.rows E) u := by
  intro f hf l
  rw [hu]
  exact hf _ ⟨l,p,y,w,c,hp,he,hc,hy,rfl⟩

namespace Record
variable (h : B.Record E v a x z s)
include h

theorem points (ht : 0 ≤ t) :
    Ray (B.rows E) (reVec (showAt (x t) (z t) (angle (a+t)))) ∧
    Ray (B.rows E) (reVec (showAt (x t) (z t) (-angle (a+t)))) := by
  obtain ⟨c,hc,_,hy⟩ := h.sample t ht
  have hx := h.real t ht
  have he := (h.flight.fixed ht).trans h.norm
  exact ⟨ray_of (cx_panel hx.1 hx.2 (angle_real _)) (Phase.circle_angle _) he hc hy,
    ray_of (cx_panel hx.1 hx.2 (cx_minus _)) (Phase.circle_angle _).neg he hc.turn
      (by rw [B.exchange_pos,hy])⟩

theorem readout (r : Selector n k) (ht : 0 ≤ t) :
    B.screen E r (x t) (z t) (a+t) (Port.d true) = s * B.screen E r (x t) (z t) (a+t) (Port.d false) := by
  obtain ⟨c,hc,hs,hy⟩ := h.sample t ht
  have hx := h.real t ht
  exact B.screen_prop E r ((cx_panel hx.1 hx.2 (angle_real (a+t))).trans
    (by rw [hy])) ((cx_panel hx.1 hx.2 (cx_minus (a+t))).trans (by rw [B.exchange_pos,hy])) hc hs

theorem detect (hr : B.detects r) :
    ∃ t, 0 ≤ t ∧ B.screen E r (x t) (z t) (a+t) (Port.d false) ≠ 0 := by
  let t := (Real.pi/2+Real.pi)-a
  have ht : 0 ≤ t := by unfold t; linarith [h.phase.2,Real.pi_pos]
  have hp : -angle (a+t) = angle (Real.pi/2) := by
    rw [show a+t = Real.pi/2 + Real.pi by unfold t; ring,Phase.angle_pi,neg_neg]
  have hx := h.real t ht
  have he : aeval (reVec (showAt (x t) (z t) (-angle (a+t)))) (B.mark r) ≠ 0 := by
    apply mt (Complex.ofReal_eq_zero.mpr)
    rw [cast_eval,cx_panel hx.1 hx.2 (cx_minus _),hp,B.mark_eq]
    exact hr
  refine ⟨t,ht,?_⟩
  rw [B.screenD]
  exact (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero he))).ne'

end Record
end Setup
end SwitchingUES.Waves
