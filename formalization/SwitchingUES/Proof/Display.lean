module

public import SwitchingUES.Proof.Wheel

/-! Assembly of the concrete script. The observables of the two normalized points give the same clock and the same ordinary state. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors MvPolynomial

variable (E : EdgeSystem k) (r : Selector n k)

def script : Script (GridIx n) (Ax n) where
  U := B.U.chain
  A := B.U.grid
  h := base
  σ := signs
  G := B.rows E
  p := Port.make (fun j => X (cell j,none)) (X (zcell,none))
    B.U.spokePoly B.U.wheelPoly (B.mark r ^ 2) (B.mark r * B.numerator r E)
  aff := B.U.grid_aff
  skew := B.U.grid_skew

def screen (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :=
  (B.script E r).mean (reVec (showAt x z (angle s))) (reVec (showAt x z (-(angle s))))

theorem screenP (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :
    B.screen E r x z s ∘ Port.P = reVec x := by
  funext i
  change (2:ℝ)⁻¹ * (aeval (reVec (showAt x z (angle s))) (X (cell i,none) : QPoly (GridIx n)) +
    aeval (reVec (showAt x z (-(angle s)))) (X (cell i,none) : QPoly (GridIx n))) = _
  rw [aeval_X,aeval_X]
  simp only [reVec,show_x]; ring

theorem screenZ (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :
    B.screen E r x z s Port.Z = z.re := by
  change (2:ℝ)⁻¹ * (aeval (reVec (showAt x z (angle s))) (X (zcell,none) : QPoly (GridIx n)) +
    aeval (reVec (showAt x z (-(angle s)))) (X (zcell,none) : QPoly (GridIx n))) = _
  rw [aeval_X,aeval_X]
  simp only [reVec,show_z]; ring

theorem screenE (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :
    B.screen E r x z s ∘ Port.E = B.U.spoke s := by
  funext i
  change (2:ℝ)⁻¹ * (aeval (reVec (showAt x z (angle s))) (B.U.spokePoly i) +
    aeval (reVec (showAt x z (-(angle s)))) (B.U.spokePoly i)) = _
  rw [← Phase.angle_pi,B.U.spoke_value,B.U.spoke_value,B.U.spoke_pi]
  ring

theorem screenR (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :
    B.screen E r x z s ∘ Port.R = B.U.wheel s := by
  funext i
  change (2:ℝ)⁻¹ * (aeval (reVec (showAt x z (angle s))) (B.U.wheelPoly i) +
    aeval (reVec (showAt x z (-(angle s)))) (B.U.wheelPoly i)) = _
  rw [← Phase.angle_pi,B.U.wheel_value,B.U.wheel_value,B.U.wheel_pi]
  ring

theorem screenD (x : Ax n → ℂ) (z : ℂ) (s : ℝ) :
    B.screen E r x z s (Port.d false) =
      (2:ℝ)⁻¹ * ((aeval (reVec (showAt x z (angle s))) (B.mark r)) ^ 2 +
        (aeval (reVec (showAt x z (-(angle s)))) (B.mark r)) ^ 2) := by
  rw [← map_pow,← map_pow]; rfl

theorem screen_prop {u w : Vec (GridIx n)} {p : Phase} {z : ℂ} {d : Data k} {s : ℝ}
    (hu : cx u = showAt (B.position p (cx d)) z p)
    (hw : cx w = showAt (B.position (-p) (cx (exchange d))) z (-p))
    (hd : Valid E d) (hs : group d false E.rho = s) :
    (B.script E r).mean u w (Port.d true) = s * (B.script E r).mean u w (Port.d false) := by
  have e := B.prop r E hu hs
  have f := B.prop r E hw (hd.coord.symm.trans hs)
  change (2:ℝ)⁻¹ * (aeval u (B.mark r * B.numerator r E) + aeval w (B.mark r * B.numerator r E)) =
    s * ((2:ℝ)⁻¹ * (aeval u (B.mark r ^ 2) + aeval w (B.mark r ^ 2)))
  rw [e,f]; ring

end Setup
end SwitchingUES.Waves
