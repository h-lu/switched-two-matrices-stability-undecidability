module

public import SwitchingUES.Proof.Stitch

/-! On a single arc the remaining coordinate is a smooth positive square root. Differentiating the exact energy identity recovers the last row of the pencil. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Tensors
variable {B} {a : ℝ} {c : Data k}

theorem smooth_pos (B : Setup n k) (a : ℝ) (c : Data k) (i : Ax n) :
    ContDiff ℝ 1 (fun t => B.position (angle (a+t)) (cx c) i) := by
  simp only [← Phase.move_angle,B.pos_move]
  change ContDiff ℝ 1 (fun t => B.U.coord i (jets t (B.S.pulse n (angle a) (cx c))))
  simp only [jet_symbol]
  exact smooth_ev _

theorem smooth_cost (B : Setup n k) (a : ℝ) (c : Data k) :
    ContDiff ℝ 1 (fun t => B.cost (a+t) c) := by
  simp only [cost,size,Complex.normSq_zero,add_zero]
  apply ContDiff.sum
  intro i _
  have e := Complex.reCLM.contDiff.comp (B.smooth_pos a c i)
  have f := Complex.imCLM.contDiff.comp (B.smooth_pos a c i)
  simp only [Complex.normSq_apply]
  exact (e.mul e).add (f.mul f)

theorem Small.smooth_fuel (h : B.Small) (ha : Bounded c) (a : ℝ) :
    ContDiff ℝ 1 (fun t => (B.fuel (a+t) c:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub (B.smooth_cost a c)).sqrt
    (fun r => sub_ne_zero.mpr (by linarith [(h (a+r) c ha).1])))

def command (B : Setup n k) (s : ℝ) (c : Data k) := B.rate s c / B.fuel s c

theorem Small.command_eq (h : B.Small) (ha : Bounded c) (s : ℝ) :
    (B.command s c:ℂ) * B.fuel s c = B.thrust (angle s) (cx c) := by
  have e : B.fuel s c ≠ 0 := by linarith [h.fuel_pos ha s]
  rw [command,Complex.ofReal_div,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr e)]
  exact B.thrust_real s c

theorem Small.drive (h : B.Small) (ha : Bounded c) (a t : ℝ) (i : Ax n) :
    HasDerivAt (fun r => B.position (angle (a+r)) (cx c) i)
      (B.U.dr (B.command (a+t) c) (B.position (angle (a+t)) (cx c)) (B.fuel (a+t) c) i) t := by
  rw [Bank.dr,h.command_eq ha]; exact B.pos_der _ _ _ _

theorem from_energy {U : Bank n} {p : PathP n} {z : Trace} {s : ℝ}
    (hp : ∀ i, HasDerivAt (fun r => p r i) (U.dr s (p t) (z t) i) t)
    (hd : DifferentiableAt ℝ z t) (hz : z t ≠ 0)
    (he : ∀ r, Waves.energy (p r) (z r) = 1) :
    HasDerivAt z (-((s:ℂ)*sense (p t))) t := by
  have hx := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i r => p r i * p r i)
    (fun i _ => (hp i).mul (hp i))
  have hu := (hx.add (hd.hasDerivAt.mul hd.hasDerivAt)).unique
    ((hasDerivAt_const t (1:ℂ)).congr_of_eventuallyEq (Eventually.of_forall he))
  have hv := U.transfer (p t) (p t) s (z t) (z t)
  have eq : deriv z t = -((s:ℂ)*sense (p t)) := by
    apply mul_left_cancel₀ hz
    linear_combination (hu - hv)/2
  exact eq ▸ hd.hasDerivAt

theorem Small.consume (h : B.Small) (ha : Bounded c) (a t : ℝ) :
    HasDerivAt (fun r => (B.fuel (a+r) c:ℂ))
      (-((B.command (a+t) c:ℂ) * sense (B.position (angle (a+t)) (cx c)))) t :=
  from_energy (p := fun r => B.position (angle (a+r)) (cx c))
    (h.drive ha a t) ((h.smooth_fuel ha a).differentiable one_ne_zero t)
    (Complex.ofReal_ne_zero.mpr (by linarith [h.fuel_pos ha (a+t)])) (fun r => h.energy ha (a+r))

end Setup
end SwitchingUES.Waves
