module

public import SwitchingUES.Proof.Slices

/-! Angular derivatives of polynomial evaluations in a clock chart and recovery of finite-clock span membership. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Tensors MvPolynomial
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {p q : Phase}
namespace Lens
variable {L : Lens n} {x : Ax n → ℂ} {z τ h : ℂ}


def clockAt (i : LeftIx n) (u : Panel n) : Phase := fun b => u (i,some b) * (u (i,none))⁻¹
def readP (u : Panel n) (i : Ax n) := u (cell i,none) * (u base)⁻¹

theorem scaled_clock {c : ℂ} {i : LeftIx n} (e : (c • showAt x z p) (i,none) ≠ 0) :
    clockAt i (c • showAt x z p) = p := by
  simp only [Pi.smul_apply,smul_eq_mul,showAt,panel,square,rhs_t,mul_one] at e
  funext b
  simp only [clockAt,Pi.smul_apply,smul_eq_mul,showAt,panel,square,rhs_p,rhs_t,mul_one]
  rw [← mul_assoc,mul_right_comm,mul_inv_cancel₀ e,one_mul]

theorem scaled_P {c : ℂ} (e : (c • showAt x z p) base ≠ 0) :
    readP (c • showAt x z p) = x := by
  simp only [Pi.smul_apply,smul_eq_mul,show_base,mul_one] at e
  funext i
  simp only [readP,Pi.smul_apply,smul_eq_mul,show_x,show_base,mul_one]
  rw [mul_right_comm,mul_inv_cancel₀ e,one_mul]

theorem get_P (x : Ax n → ℂ) (z : ℂ) (p : Phase) : readP (showAt x z p) = x := by
  funext i; simp [readP]

theorem get_clock (x : Ax n → ℂ) (z : ℂ) (p : Phase) : clockAt none (showAt x z p) = p := by
  funext b; change showAt x z p (none,some b) * (showAt x z p base)⁻¹ = _; simp

theorem has_clock (L : Lens n) {i : LeftIx n} (e : L.y (i,none) ≠ 0) (b : Bool) :
    L.D.Has (fun u => clockAt i u b) :=
  (L.var' _).mul ((L.var' _).inv e)

theorem has_state {q : Panel n → Phase} (hq : ∀ b, L.D.Has (fun u => q u b))
    (U : Bank n) (f : Ang) (i : Ax n) :
    L.D.Has (fun u => U.stateAt f (q u) i) := Probe.Has.eval hq _

theorem has_bottom (L : Lens n) (B : Setup n k) (i : Ax n) :
    L.D.Has (fun _ => B.bottom i) := by
  exact has_state (q := fun _ => 0) (fun _ => L.D.zero.has) _ _ _

theorem Accept.vanish (ha : L.Accept B E) (ey : L.y = panel 0 x z 1 p)
    (hp : p.circle) (hw : p true ≠ 0) (hn : lhs 0 x z ≠ 0) :
    ∃ a, x = (B.M p).mulVec a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change lhs 0 x z i ≠ 0 at hi
  have he : L.y (i,none) ≠ 0 := by simp [ey,panel,square,hi]
  have hq := L.has_clock he
  have eq : clockAt i L.y = p := by
    funext b; simp only [ey,clockAt,panel,square,rhs_t,rhs_p,mul_one]
    rw [mul_right_comm,mul_inv_cancel₀ hi,one_mul]
  let y (u : Panel n) := (fun a => u (cell a,none)) - u base • B.G (clockAt i u)
  have hy (a) : L.D.Has (fun u => y u a) :=
    (L.var' _).sub ((L.var' _).mul (has_state hq _ _ _))
  have u := Probe.Tests.span (M := fun u => B.M (clockAt i u)) (y := y)
    (Probe.Tests.restrict ha (L.var' _) he) (fun a j => has_state hq _ _ a)
    hy (by rw [show L.D.x = L.y from rfl,eq]; exact B.injective _ hp hw) (by
      rintro _ ⟨⟨c,q,w,t,a,_,_,_,rfl,rfl⟩,ec⟩
      refine ⟨c • cx a,?_⟩
      unfold y
      rw [scaled_clock ec,Matrix.mulVec_smul]
      simp only [Pi.smul_apply,smul_eq_mul,show_x,show_base,mul_one]
      change c • B.position q (cx a) - _ = _
      rw [Setup.position,smul_add,add_sub_cancel_left])
  have ex : y L.D.x = x := by
    change y L.y = _
    funext j; simp [y,ey,panel,square,base]
  rwa [show L.D.x = L.y from rfl,eq,show y L.y = x from ex] at u

theorem angular_eval {q : Panel n → Phase} {a : ℂ}
    (hq : ∀ b, L.D.Germ (fun u => q u b) (a * (q L.y).vel b))
    (f : Ang) : L.D.Germ (fun u => aeval (q u) f) (a * aeval (q L.y) (angular f)) := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa [angular] using L.D.rat r
  | add f g h k =>
    have e : angular (f+g) = angular f + angular g := by
      unfold angular; rw [map_add,map_add]; ring
    simpa only [e,map_add,mul_add] using h.add k
  | mul_X f i h =>
    have e : angular (f*X i) = angular f * X i + f * angular (X i) := by
      unfold angular; rw [pderiv_mul,pderiv_mul]; ring
    have r : aeval (q L.y) (angular (X i)) = (q L.y).vel i := by
      cases i <;> simp [angular]
    refine (h.mul (hq i)).congr (fun u => by rw [map_mul,aeval_X]) ?_
    rw [e,map_add,map_mul,map_mul,aeval_X,r,show L.D.x = L.y from rfl]
    ring

theorem angular_state {q : Panel n → Phase} {a : ℂ}
    (hq : ∀ b, L.D.Germ (fun u => q u b) (a * (q L.y).vel b))
    (U : Bank n) (f : Ang) (i : Ax n) :
    L.D.Germ (fun u => U.stateAt f (q u) i) (a * U.stateAt (angular f) (q L.y) i) := by
  rw [← U.vel_at]; exact angular_eval hq _

end Lens
end SwitchingUES.Waves
