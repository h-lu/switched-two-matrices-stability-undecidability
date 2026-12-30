module

public import SwitchingUES.Proof.Regularity

/-! Conjugation commutes with the rational polynomials. Unique comparison of two flights recovers a real phase, real states and real slots. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors MvPolynomial
variable {I : Type} {n k : ℕ} {B : Setup n k} {E : EdgeSystem k}
    {p : Phase} {v : Law} {x : PathP n} {z : Trace}

def reflect (f : I → ℂ) (i : I) := conj (f i)

theorem real_vec {f : I → ℂ} (h : f = reflect f) : cx (reVec f) = f :=
  funext fun i => Complex.conj_eq_iff_re.mp (congrFun h.symm i)

theorem star_eval (f : I → ℂ) (P : QPoly I) : aeval (reflect f) P = conj (aeval f P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add f g h k => rw [map_add,map_add,map_add,h,k]
  | mul_X f i h => rw [map_mul,map_mul,map_mul,h,aeval_X,aeval_X]; rfl

theorem Phase.star_move (p : Phase) (t : ℝ) : p.star.move t = (p.move t).star := by
  funext i; cases i <;> simp [move_c,move_s,star,-Complex.ofReal_cos,-Complex.ofReal_sin]

@[simp] theorem Phase.star_angle (a : ℝ) : (angle a).star = angle a := by
  funext i; cases i <;> simp [star,-Complex.ofReal_cos,-Complex.ofReal_sin]

@[simp] theorem reflect_real (f : I → ℝ) : reflect (cx f) = cx f := by
  funext i; simp [reflect,cx]

namespace Setup

theorem star_position (B : Setup n k) (p : Phase) (c : Slot k → ℂ) :
    B.position p.star (reflect c) = reflect (B.position p c) := by
  change B.position (reflect p) _ = _
  funext i
  change B.position (reflect p) _ i = conj (B.position p c i)
  simp only [position,Pi.add_apply,G,M,Matrix.of_apply,Bank.stateAt,Matrix.mulVec,
    dotProduct,star_eval]
  simp only [reflect,map_add,map_sum,map_mul]

theorem position_real (B : Setup n k) (a : ℝ) (c : Data k) :
    cx (reVec (B.position (angle a) (cx c))) = B.position (angle a) (cx c) := by
  apply real_vec
  simpa using B.star_position (angle a) (cx c)

theorem star_thrust (B : Setup n k) (p : Phase) (c : Slot k → ℂ) :
    B.thrust p.star (reflect c) = conj (B.thrust p c) := by
  change B.thrust (reflect p) _ = _
  simp only [thrust,Bank.forceAt,star_eval]
  simp [reflect]

theorem thrust_real (B : Setup n k) (a : ℝ) (c : Data k) :
    ((B.thrust (angle a) (cx c)).re : ℂ) = B.thrust (angle a) (cx c) := by
  apply Complex.conj_eq_iff_re.mp
  simpa using (B.star_thrust (angle a) (cx c)).symm

theorem Fits.star (h : B.Fits p x) : B.Fits p.star (fun t => reflect (x t)) := by
  intro r hr hw
  rw [Phase.star_move] at hw ⊢
  obtain ⟨a,e⟩ := h r hr (fun hz => hw (by simp [Phase.star,hz]))
  exact ⟨reflect a,by rw [star_position,← e]⟩

theorem Accepted.real (h : B.Accepted E v p x z) :
    (∃ a, p = angle a) ∧ ∀ t, 0 ≤ t → cx (reVec (x t)) = x t ∧ ((z t).re:ℂ) = z t := by
  obtain ⟨hp,he⟩ := B.compare h.circle h.circle.star h.flight h.flight.star h.fits h.fits.star
  refine ⟨h.circle.angle (hp.imp (fun e => by rw [e]) (fun e => by rw [e,Phase.chi_neg])),?_⟩
  intro t ht
  obtain ⟨hx,hz⟩ := he t ht
  exact ⟨real_vec hx,Complex.conj_eq_iff_re.mp hz.symm⟩

structure Run (B : Setup n k) (E : EdgeSystem k) (v : Law)
    (a : ℝ) (x : PathP n) (z : Trace) : Prop where
  flight : Flight B.U v x z
  norm : energy (x 0) (z 0) = 1
  real : ∀ t, 0 ≤ t → cx (reVec (x t)) = x t ∧ ((z t).re:ℂ) = z t
  edge : ∀ t, 0 ≤ t → Real.sin (a+t) ≠ 0 →
    ∃ c, Valid E c ∧ x t = B.position (angle (a+t)) (cx c)

theorem Run.fits {a : ℝ} (h : B.Run E v a x z) : B.Fits (angle a) x := by
  intro t ht hw
  rw [Phase.move_angle] at hw ⊢
  obtain ⟨c,_,he⟩ := h.edge t ht.le (by simpa only [Phase.angle_s,ne_eq,Complex.ofReal_eq_zero] using hw)
  exact ⟨_,he⟩

theorem position_inj (B : Setup n k) {a : ℝ} (ha : Real.sin a ≠ 0) :
    Function.Injective (B.position (angle a)) :=
  fun _ _ e => B.injective _ (Phase.circle_angle _) (by simpa only [Phase.angle_s,ne_eq,Complex.ofReal_eq_zero]) (add_left_cancel e)

theorem Accepted.run (h : B.Accepted E v p x z) : ∃ a, B.Run E v a x z := by
  obtain ⟨⟨a,rfl⟩,hr⟩ := h.real
  refine ⟨a,h.flight,h.norm,hr,fun t ht he => ?_⟩
  obtain ⟨c,hx,hc⟩ := h.data t ht (by simpa only [Phase.move_angle,Phase.angle_s,ne_eq,Complex.ofReal_eq_zero])
  rw [Phase.move_angle] at hx
  have er : c = reflect c := by
    apply B.position_inj he
    have eq := B.star_position (angle (a+t)) c
    rw [Phase.star_angle,← hx,← (hr t ht).1,reflect_real] at eq
    rw [eq,(hr t ht).1,← hx]
  exact ⟨_,hc _ (real_vec er).symm,by rw [real_vec er,hx]⟩

end Setup
end SwitchingUES.Waves
