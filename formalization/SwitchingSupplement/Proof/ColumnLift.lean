module

public import SwitchingSupplement.Proof.ColumnRead

/-! Normalized trajectories lift with the three prescribed scales on full or partial intervals. Adapted from LiftScale in the checked line proof. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

variable {S : Detector p I J O} {ξ : ℚ} {s ρ : Point p}
  {v : Law} {x : ℝ → Vec (Space p I J)} {T : ℝ → Vec I} {t : ℝ}

def assemble (S : Detector p I J O) (ξ : ℚ) (s : Point p) (w : Vec I) : Vec (Space p I J) :=
  Sum.elim (Sum.elim w (Sum.elim (S.P w + ∑ i, S.E i w) (fun _ => S.Z w)))
    (fun e => let l := e.1
      Sum.elim w (Sum.elim (κ ξ s l • w)
        (Sum.elim (S.E l w - κ ξ s l • S.P w)
          (Sum.elim (fun _ => -(κ ξ s l*S.Z w)) (S.R l w)))) e.2)

theorem assemble_ne (ne : T 0 ≠ 0) : assemble S ξ s (T 0) ≠ 0 :=
  fun h => ne (funext fun i => congrFun h (tx i))

variable {U : Set ℝ} (h : S.Track v T s U)

include h in
theorem assemble_rows (ξ : ℚ) (ht : t ∈ U) : Rows S ξ (assemble S ξ s (T t)) := by
  refine ⟨h.output t ht,fun _ => h.output t ht,fun i j => ?_,fun j => ?_,rfl,fun i j => ?_,
    fun i => ?_,fun _ _ => rfl,fun i => ?_⟩
  · change S.C j (κ ξ s i • T t) = 0
    rw [(S.ratC j).scale,h.output _ ht,mul_zero]
  · exact congrArg (S.P (T t) j + ·) (Finset.sum_apply j _ _)
  · exact congrArg (S.E i (T t) j - ·) ((S.ratP j).scale _ _).symm
  · exact congrArg Neg.neg (S.ratZ.scale _ _).symm
  change S.d₀ (κ ξ s i • T t) = S.d₀ (T t) + (ξ:ℝ)*S.d i (T t)
  rw [S.rat₀.scale,h.readout t ht,κ]
  ring

theorem assemble_ac (g : Regular T) : Regular (fun t => assemble S ξ s (T t)) := by
  rintro ((i|j|⟨⟩)|⟨l,i|i|j|⟨⟩|b⟩)
  · exact g i
  · have a := (Form.sum Finset.univ (u := fun i w => S.E i w j)
      (fun i _ => S.ratE i j)).ac g
    change AC (fun t => S.P (T t) j + (∑ i, S.E i (T t)) j)
    simpa only [Finset.sum_apply] using ((S.ratP j).ac g).add a
  · exact S.ratZ.ac g
  · exact g i
  · exact (g i).scale _
  · exact ((S.ratE l j).ac g).sub (((S.ratP j).ac g).scale _)
  · exact ((S.ratZ.ac g).scale _).neg
  exact (S.ratR l b).ac g

theorem rate {f : Law} {r z : ℝ} (a : HasDerivAt f r t) (e : z = r) :
    HasDerivAt f z t := e.symm ▸ a

include h in
theorem assemble_motion (ξ : ℚ) :
    Motion (move S ξ s) v (fun t => assemble S ξ s (T t)) := by
  refine ⟨assemble_ac h.motion.ac,?_⟩
  filter_upwards [h.jets,h.motion.der] with t hj hd
  let u := assemble S ξ s (T t)
  have hp : u ∘ px = S.P (T t) + ∑ i, S.E i (T t) := rfl
  have hy (l) : u ∘ py l = S.E l (T t) - κ ξ s l • S.P (T t) := rfl
  have hz : u zx = S.Z (T t) := rfl
  have hi (l) : u (zy l) = -(κ ξ s l * S.Z (T t)) := rfl
  have hr (l) : u (rr l false) = S.R l (T t) false := rfl
  intro k
  rcases k with (i|j|⟨⟩)|⟨l,i|i|j|⟨⟩|b⟩
  · exact hd i
  · change HasDerivAt (fun r => S.P (T r) j + (∑ i, S.E i (T r)) j)
      (S.U.drive (v t) (u ∘ px) (u zx) j) t
    simp only [hp,hz,Finset.sum_apply]
    have e : S.U.A (S.P (T t) + ∑ i, S.E i (T t)) j =
        S.U.A (S.P (T t)) j + ∑ i, S.U.A (S.E i (T t)) j :=
      ((S.U.ratA j).plus _ _).trans (congrArg (S.U.A (S.P (T t)) j + ·)
        (form_sum (S.U.ratA j) _))
    refine rate ((hj.p j).add (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hj.e i j))) ?_
    rw [Chain.drive,e,Chain.drive]
    ring
  · change HasDerivAt _ (-(v t * S.U.obs (u ∘ px)) + v t * ∑ l, u (rr l false)) t
    refine rate hj.z ?_
    simp only [hp,hr,S.U.ratObs.plus,form_sum S.U.ratObs,hj.obs]
    ring
  · exact hd i
  · change HasDerivAt _ (S.K (v t) (κ ξ s l • T t) i) t
    rw [(S.pencil i).scale]
    exact (hd i).const_mul _
  · change HasDerivAt _ (S.U.drive (v t) (u ∘ py l) (u (zy l)) j) t
    rw [hy,hi]
    have e : S.U.A (S.E l (T t) - κ ξ s l • S.P (T t)) j =
        S.U.A (S.E l (T t)) j - κ ξ s l * S.U.A (S.P (T t)) j :=
      ((S.U.ratA j).minus _ _).trans
        (congrArg (S.U.A (S.E l (T t)) j - ·) ((S.U.ratA j).scale _ _))
    refine rate ((hj.e l j).sub ((hj.p j).const_mul _)) ?_
    rw [Chain.drive,e,Chain.drive]
    ring
  · change HasDerivAt _ (-(v t * S.U.obs (u ∘ py l)) + v t * u (rr l false)) t
    rw [hy,hr,S.U.ratObs.minus,hj.obs,S.U.ratObs.scale]
    refine rate ((hj.z.const_mul (κ ξ s l)).neg) ?_
    ring
  cases b
  · change HasDerivAt _ (spin (S.freq l) (S.R l (T t)) false -
      (v t * u (zy l) + κ ξ s l * v t * u zx)) t
    rw [hi,hz]
    refine rate (hj.r l false) ?_
    ring
  change HasDerivAt _ (spin (S.freq l) (S.R l (T t)) true - 0) t
  rw [sub_zero]
  exact hj.r l true

end SwitchingUES.Supplement.Column
