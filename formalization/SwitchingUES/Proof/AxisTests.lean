module

public import SwitchingUES.Proof.ColumnScale

/-! The two homogeneous tests at the isotropic clock. The leading pilot forces the constant coordinate to vanish. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Tensors MvPolynomial
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {p q : Phase}
namespace Lens
variable {L : Lens n} {x : Ax n → ℂ} {z τ h : ℂ}


def axisPhase (i : LeftIx n) (u : Panel n) : Phase := fun b => u (i,some b)
def residual (B : Setup n k) (j : RightIx) (u : Panel n) :=
  (fun i => u (cell i,j)) - u (none,j) • B.bottom
def corrected (B : Setup n k) (i : LeftIx n) (j : RightIx) (u : Panel n) :=
  u (i,none) ^ bandSize n • residual B j u -
    (u (none,j)*B.coefficient) • B.waveTop (axisPhase i u)

theorem has_residual (L : Lens n) (B : Setup n k) (j : RightIx) (a : Ax n) :
    L.D.Has (fun u => residual B j u a) :=
  (L.var' _).sub ((L.var' _).mul (L.has_bottom B a))

theorem has_corrected (L : Lens n) (B : Setup n k) (i : LeftIx n) (j : RightIx) (a : Ax n) :
    L.D.Has (fun u => corrected B i j u a) :=
  (((L.var' _).pow _).mul (L.has_residual B j a)).sub
    (((L.var' _).mul (L.D.rat _).has).mul
      (has_state (q := axisPhase i) (fun _ => L.var' _) B.U (markerPoly n) a))

theorem phase_eq (i : LeftIx n) (c : ℂ) :
    axisPhase i (c • showAt x z p) = (c*lhs 1 x z i) • p := by
  funext b; simp [axisPhase,showAt,panel,square,mul_assoc]

theorem residual_eq (B : Setup n k) (j : RightIx) (c : ℂ) :
    residual B j (c • showAt x z p) =
      (c*rhs 1 p j) • x - (c*rhs 1 p j) • B.bottom := by
  funext a
  simp only [residual,showAt,panel,square,Pi.sub_apply,Pi.smul_apply,lhs_x,lhs_h,smul_eq_mul]
  ring

theorem axis_samples {i : LeftIx n} {j : RightIx} {u : Panel n}
    (hu : u ∈ B.samples E) (e : u (i,j) ≠ 0) :
    (∃ c, residual B j u = (B.high (axisPhase i u)).mulVec c) ∧
    (∃ c, corrected B i j u = (B.low (axisPhase i u)).mulVec c) := by
  rcases hu with ⟨c,p,x,z,a,hp,_,_,rfl,rfl⟩
  let x := B.position p (cx a)
  have hz : c * lhs 1 x z i ≠ 0 := by
    change c * (lhs 1 x z i * rhs 1 p j) ≠ 0 at e
    rw [← mul_assoc] at e; exact left_ne_zero_of_mul e
  unfold corrected
  rw [phase_eq,residual_eq]
  have ht : (c • showAt x z p) (i,none) = c*lhs 1 x z i := by simp [showAt,panel,square]
  have hh : (c • showAt x z p) (none,j) = c*rhs 1 p j := by simp [showAt,panel,square]
  rw [ht,hh]
  exact ⟨B.high_sample hz _ hp _,B.low_sample hz _ hp _⟩

theorem Accept.axis (ha : L.Accept B E) (ey : L.y = panel h x z 0 p)
    (hp : p.axis) (hn : lhs h x z ≠ 0) :
    h = 0 ∧ ∃ c, x = (B.high p).mulVec c := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change lhs h x z i ≠ 0 at hi
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hp.1
  change p b ≠ 0 at hb
  let j := some b
  have e : L.y (i,j) ≠ 0 := by rw [ey]; exact mul_ne_zero hi hb
  have hq : axisPhase i L.y = lhs h x z i • p := by rw [ey]; rfl
  have hax : (axisPhase i L.y).axis := hq.symm ▸ hp.scale hi
  have ht := Probe.Tests.restrict ha (L.var' _) e
  have hv (b) : L.D.Has (fun u => axisPhase i u b) := L.var' _
  obtain ⟨c,hc⟩ := ht.span (M := fun u => B.low (axisPhase i u)) (y := corrected B i j)
    (fun a _ => has_state hv _ _ a) (L.has_corrected B i j) (B.low_full hax)
    (fun u h => (axis_samples h.1 h.2).2)
  have hz : L.y (i,none) = 0 := by simp [ey,panel,square]
  have hu : L.y (none,j) = h * p b := by rw [ey]; rfl
  change corrected B i j L.y = (B.low (axisPhase i L.y)).mulVec c at hc
  rw [corrected,hz,zero_pow (show bandSize n ≠ 0 by unfold bandSize; omega),zero_smul,
    zero_sub,← neg_smul,hu] at hc
  have h₀ : h = 0 := by
    have ht := neg_eq_zero.mp (B.no_top hax hc)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right B.coeff_ne)).resolve_right hb
  have hf : Function.Injective (B.high (axisPhase i L.y)).mulVec := by
    simpa using (B.high_full hax 0).injective
  have hr := ht.span (M := fun u => B.high (axisPhase i u)) (y := residual B j)
    (fun a _ => has_state hv _ _ a) (L.has_residual B j) hf
    (fun u h => (axis_samples h.1 h.2).1)
  change ∃ c, residual B j L.y = (B.high (axisPhase i L.y)).mulVec c at hr
  have hy : residual B j L.y = p b • x := by
    funext a
    simp [residual,ey,panel,square,j,h₀,mul_comm]
  rw [hy,hq,B.high_same hi] at hr
  obtain ⟨d,hd⟩ := hr
  exact ⟨h₀,(p b)⁻¹ • d,by rw [Matrix.mulVec_smul,← hd,inv_smul_smul₀ hb]⟩

end Lens
end SwitchingUES.Waves
