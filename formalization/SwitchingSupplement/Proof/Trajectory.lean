module

public import SwitchingSupplement.Proof.ArrayRows

/-! Canonical tensor motion and the oscillator equations for all output planes. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves
open scoped Classical

variable {d k n m r : ℕ} {B : Setup n k} {S : Graph.System d k}
  {W : TestRows (GridIx n) (m+1) r} {R : BankRows d n (grade m)}
  {j : Fin (d+1) → Fin n} {x : PathP n} {z : Trace} {v : Law} {s : Point (d+1)} {a t : ℝ}


def panelAt (x : PathP n) (z : Trace) (p : Phase) (t : ℝ) :=
  reVec (showAt (x t) (z t) p)

def traj (m : ℕ) (x : PathP n) (z : Trace) (a t : ℝ) :=
  pairAvg (grade m) (panelAt x z (angle (a+t)) t) (panelAt x z (-angle (a+t)) t)

theorem moving (h : Flight B.U v x z) (a : ℝ) (m : ℕ) :
    Motion (tensor B.U.grid (grade m)) v (traj m x z a) := by
  have h1 : Motion B.U.grid v (fun t => panelAt x z (angle (a+t)) t) := by
    simpa only [Phase.move_angle,panelAt,showAt] using (h.panel_duo 1 1 (angle a)).real
  have h2 : Motion B.U.grid v (fun t => panelAt x z (-angle (a+t)) t) := by
    simpa only [Phase.move_neg,Phase.move_angle,panelAt,showAt] using
      (h.panel_duo 1 1 (-angle a)).real
  have e := tensor_aff B.U.grid_aff (grade m)
  exact (add_motion e (power_motion B.U.grid_aff _ h1)
    (power_motion B.U.grid_aff _ h2)).scale e _

@[simp] theorem panelAt_key (p : Phase) : panelAt x z p t Waves.base = 1 := by
  simp only [panelAt,reVec,show_base,Complex.one_re]

theorem traj_key : traj m x z a t key = 1 := by
  simp [traj,key,pairAvg,power]
  norm_num

theorem traj_cell (i : GridIx n) : traj m x z a t (atCell i) =
    (2:ℝ)⁻¹ * (panelAt x z (angle (a+t)) t i + panelAt x z (-angle (a+t)) t i) := by
  simp only [traj,grade,pairAvg,Pi.smul_apply,smul_eq_mul,Pi.add_apply,atCell,power_cons,
    power_key _ (panelAt_key (x := x) (z := z) (t := t) _),mul_one]

theorem traj_P : (machine B.U j W R).P (traj m x z a t) = reVec (x t) := by
  funext i
  change traj _ _ _ _ _ (atCell (cell i,none)) = _
  rw [traj_cell]
  simp only [panelAt,reVec,show_x]
  ring

theorem traj_Z : (machine B.U j W R).Z (traj m x z a t) = (z t).re := by
  change traj _ _ _ _ _ (atCell (zcell,none)) = _
  rw [traj_cell]
  simp only [panelAt,reVec,show_z]
  ring

def turn (U : Bank n) (i : Fin n) := { U with base := i }

theorem traj_R (hr : senses B S j R) (i : Fin (d+1)) :
    (machine B.U j W R).R i (traj m x z a t) = (turn B.U (j i)).wheel (a+t) := by
  funext b
  change act (R (spoke i b)) _ = _
  rw [traj,pairAvg,(form _).scale,(form _).plus]
  change (2:ℝ)⁻¹ * (read R _ (spoke i b) + read R _ (spoke i b)) = _
  rw [hr.1 _ (panelAt_key _) i b,hr.1 _ (panelAt_key _) i b,← Phase.angle_pi]
  unfold panelAt
  rw [wave_osc,wave_osc]
  change (2:ℝ)⁻¹ * ((turn B.U (j i)).wheel (a+t) b +
    (turn B.U (j i)).wheel (a+t+Real.pi) b) = _
  rw [Bank.wheel_pi]
  ring

theorem traj_E (hr : senses B S j R) (i : Fin (d+1)) :
    (machine B.U j W R).E i (traj m x z a t) = (turn B.U (j i)).spoke (a+t) := by
  funext b
  change (if b.1 = j i then (machine B.U j W R).R i (traj m x z a t) b.2 else 0) = _
  rw [traj_R hr]
  rfl

theorem traj_jets (h : Flight B.U v x z) (hr : senses B S j R) :
    ∀ᵐ t ∂time, (machine B.U j W R).Jets v (traj m x z a) t := by
  filter_upwards [(h.duo 1).real.der] with t ht
  have bp : (machine B.U j W R).P ∘ traj m x z a = fun t => reVec (x t) :=
    funext fun _ => traj_P
  have bz : (machine B.U j W R).Z ∘ traj m x z a = fun t => (z t).re :=
    funext fun _ => traj_Z
  constructor
  · rw [bp,traj_P,traj_Z]
    exact fun i => ht (cell i)
  · rw [bz,traj_P]
    exact ht zcell
  · intro i
    have e : (machine B.U j W R).E i ∘ traj m x z a =
        fun t => (turn B.U (j i)).spoke (a+t) := funext fun _ => traj_E hr _
    rw [e,traj_E hr]
    exact (turn B.U (j i)).spoke_der a t
  · intro i
    have e : (machine B.U j W R).R i ∘ traj m x z a =
        fun t => (turn B.U (j i)).wheel (a+t) := funext fun _ => traj_R hr _
    rw [e,traj_R hr]
    exact (turn B.U (j i)).wheel_der a t
  intro i
  rw [traj_E hr,traj_R hr]
  exact (turn B.U (j i)).see _

end SwitchingUES.Supplement.Lift
