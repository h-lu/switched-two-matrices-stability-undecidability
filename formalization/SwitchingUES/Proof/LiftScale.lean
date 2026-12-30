module

public import SwitchingUES.Proof.Scales

/-! Converse scale lift. Every normalized scalar motion at s yields a nonzero free motion by using the scales 1, 1, 1+s. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
namespace Scalar

variable {S : Scalar I J D} {v : Law} {s ρ t a b c : ℝ}
    {x : ℝ → Vec (Space I J)} {T : ℝ → Vec I}


def assemble (S : Scalar I J D) (s : ℝ) (w : Vec I) : Vec (Space I J) :=
  Sum.elim (Sum.elim w (Sum.elim (S.P w + S.E w) (fun _ => S.Z w)))
    (Sum.elim w (Sum.elim ((1+s) • w)
      (Sum.elim (S.E w - (1+s) • S.P w)
        (Sum.elim (fun _ => -((1+s)*S.Z w)) (S.R w)))))

private theorem rate {f : Law} {r z : ℝ} (h : HasDerivAt f r t) (e : z = r) :
    HasDerivAt f z t := e.symm ▸ h

namespace Normal
variable (h : S.Normal v T s)
include h

theorem assemble_rows (ht : 0 ≤ t) : S.Rows (S.assemble s (T t)) := by
  refine ⟨h.quiet.output t ht,h.quiet.output t ht,(h.quiet.scale (1+s)).output t ht,
    fun _ => rfl,rfl,fun j => ?_,?_,fun _ => rfl,?_⟩
  · exact congrArg (S.E (T t) j - ·) ((S.ratP j).scale (1+s) (T t)).symm
  · exact congrArg Neg.neg (S.ratZ.scale (1+s) (T t)).symm
  · change S.d₀ ((1+s) • T t) = S.d₀ (T t) + S.d₁ (T t)
    rw [S.rat₀.scale,h.readout _ ht]; ring

theorem assemble_ac : Regular (fun t => S.assemble s (T t)) := by
  have hx := h.quiet.motion.ac
  rintro ((i|j|⟨⟩)|i|i|j|⟨⟩|b)
  · exact hx i
  · exact ((S.ratP j).ac hx).add ((S.ratE j).ac hx)
  · exact S.ratZ.ac hx
  · exact hx i
  · exact (hx i).scale _
  · exact ((S.ratE j).ac hx).sub (((S.ratP j).ac hx).scale _)
  · exact ((S.ratZ.ac hx).scale _).neg
  · exact (S.ratR b).ac hx

theorem assemble_motion : Motion (S.free.act s) v (fun t => S.assemble s (T t)) := by
  refine ⟨h.assemble_ac,?_⟩
  filter_upwards [h.jets,h.quiet.motion.der,(h.quiet.scale (1+s)).motion.der] with t hj hd hk
  let u := S.assemble s (T t)
  have hp : u ∘ px = S.P (T t) + S.E (T t) := rfl
  have hy : u ∘ py = S.E (T t) - (1+s) • S.P (T t) := rfl
  have hz : u zx = S.Z (T t) := rfl
  have hi : u zy = -((1+s) * S.Z (T t)) := rfl
  have hr : u (rr false) = S.R (T t) false := rfl
  intro k
  change HasDerivAt _ (S.free.act s (v t) u k) t
  rcases k with (i|j|⟨⟩)|i|i|j|⟨⟩|b
  · erw [act_tx]
    exact hd i
  · erw [act_px,hp,hz]
    have e : S.U.A (S.P (T t) + S.E (T t)) j =
        S.U.A (S.P (T t)) j + S.U.A (S.E (T t)) j := (S.U.ratA j).plus _ _
    refine rate ((hj.p j).add (hj.e j)) ?_
    rw [Chain.drive,e,Chain.drive]
    ring
  · erw [act_zx,hp,hr,S.U.ratObs.plus,hj.obs]
    refine rate (hj.z) ?_
    ring
  · erw [act_ty]
    exact hd i
  · erw [act_th]
    exact hk i
  · erw [act_py,hy,hi]
    have e : S.U.A (S.E (T t) - (1+s) • S.P (T t)) j =
        S.U.A (S.E (T t)) j - (1+s)*S.U.A (S.P (T t)) j := by
      exact ((S.U.ratA j).minus _ _).trans
        (congrArg (S.U.A (S.E (T t)) j - ·) ((S.U.ratA j).scale _ _))
    refine rate ((hj.e j).sub ((hj.p j).const_mul (1+s))) ?_
    rw [Chain.drive,e,Chain.drive]
    ring
  · erw [act_zy,hy,hr,S.U.ratObs.minus,hj.obs,S.U.ratObs.scale]
    refine rate ((hj.z.const_mul (1+s)).neg) ?_
    ring
  · cases b
    · erw [act_rf,hi,hz]
      have e : u ∘ rr = S.R (T t) := rfl
      rw [e]
      refine rate (hj.r false) ?_
      ring
    · erw [act_rt]
      exact hj.r true

theorem free : S.core.Free s v := by
  apply (S.free_iff _ _).mpr
  refine ⟨_,h.assemble_motion,fun _ ht => h.assemble_rows ht,?_⟩
  intro e
  apply h.ne
  funext i
  exact congrFun e (tx i)

end Normal
end Scalar
end SwitchingUES.Pencils
