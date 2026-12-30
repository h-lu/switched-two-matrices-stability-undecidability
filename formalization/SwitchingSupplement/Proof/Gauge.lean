module

public import SwitchingUES.Proof.Size

public import SwitchingSupplement.Proof.Directional
public import SwitchingSupplement.Proof.Optimal

/-! A compact family of supporting rows obtained directly from decaying listed transitions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open Matrix Real

variable {n m : ℕ}

structure Gauge (n : ℕ) where
  rows : Set (State n)
  compact : IsCompact rows
  basis : ∀ i, (1 : Mat n ℝ) i ∈ rows

namespace Gauge

variable (g : Gauge n)

def val (x : State n) := sSup ((fun u => |u ⬝ᵥ x|) '' g.rows)

def unit := {x | g.val x = 1}

theorem cont : Continuous g.val :=
  g.compact.continuous_sSup (f := fun x u => |u ⬝ᵥ x|)
    (continuous_snd.dotProduct continuous_fst).abs

theorem le {u : State n} (hu : u ∈ g.rows) (x : State n) : |u ⬝ᵥ x| ≤ g.val x :=
  le_csSup (g.compact.bddAbove_image ((continuous_id.dotProduct continuous_const).abs.continuousOn))
    ⟨u,hu,rfl⟩

variable [NeZero n]

theorem attains (x : State n) : ∃ u ∈ g.rows, |u ⬝ᵥ x| = g.val x := by
  obtain ⟨u,hu,hm⟩ := g.compact.exists_isMaxOn ⟨_,g.basis 0⟩
    (f := fun u => |u ⬝ᵥ x|) (continuous_id.dotProduct continuous_const).abs.continuousOn
  exact ⟨u,hu,(IsGreatest.csSup_eq (s := (fun u => |u ⬝ᵥ x|) '' g.rows)
    ⟨⟨u,hu,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact hm hv⟩).symm⟩

theorem val_le {x : State n} {b : ℝ} (h : ∀ u ∈ g.rows, |u ⬝ᵥ x| ≤ b) : g.val x ≤ b := by
  obtain ⟨u,hu,e⟩ := g.attains x
  exact e.ge.trans (h _ hu)

theorem nonneg (x : State n) : 0 ≤ g.val x :=
  (abs_nonneg _).trans (g.le (g.basis 0) x)

theorem lower (x : State n) : ‖x‖ ≤ g.val x := by
  apply (pi_norm_le_iff_of_nonneg (g.nonneg _)).mpr
  intro i
  have e : |((1 : Mat n ℝ).mulVec x) i| ≤ g.val x := g.le (g.basis i) x
  simpa [Real.norm_eq_abs] using e

theorem pos {x : State n} (hx : x ≠ 0) : 0 < g.val x :=
  (norm_pos_iff.mpr hx).trans_le (g.lower x)

@[simp] theorem zero : g.val 0 = 0 :=
  le_antisymm (g.val_le (by simp)) (g.nonneg _)

theorem scale (a : ℝ) (x : State n) : g.val (a • x) = |a| * g.val x := by
  apply le_antisymm
  · apply g.val_le
    intro u hu
    rw [dotProduct_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (g.le hu _) (abs_nonneg _)
  obtain ⟨u,hu,e⟩ := g.attains x
  simpa only [dotProduct_smul,smul_eq_mul,abs_mul,e] using g.le hu (a • x)

theorem normalize {x : State n} (h : x ≠ 0) : (g.val x)⁻¹ • x ∈ g.unit := by
  have a := g.pos h
  change g.val _ = 1
  rw [g.scale,abs_of_pos (by positivity),inv_mul_cancel₀ a.ne']

theorem unit_compact : IsCompact g.unit := by
  refine (isCompact_closedBall (0 : State n) 1).of_isClosed_subset (isClosed_eq g.cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (g.lower _).trans_eq hx

end Gauge

def Contracts (g : Gauge n) (A : Family m n) (a : ℝ) : Prop :=
  ∀ i t, 0 ≤ t → ∀ x, g.val ((Single.expAt (A i) t).mulVec x) ≤ exp (-a*t) * g.val x

theorem contracting [NeZero n] [NeZero m] {A : Family m n} (h : UES A) :
    ∃ g : Gauge n, ∃ a : ℝ, 0 < a ∧ Contracts g A a := by
  obtain ⟨b,hb,hb'⟩ := exists_between ((ues_iff _).mp h)
  obtain ⟨C,hC,bc⟩ := growth_bound hb
  let a := -b
  let S : Set (State n) := {u | ∃ t : ℝ, 0 ≤ t ∧ ∃ M, Reach A t M ∧
    ∃ i : Fin n, u = (exp (a*t) • M) i}
  have bd : S ⊆ Metric.closedBall 0 C := by
    rintro _ ⟨t,ht,M,hm,i,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hC.le).mpr
    intro j
    rw [Real.norm_eq_abs]
    apply (entry_le _ _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left ((hm.norm ht).trans (bc t ht)) (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add,show a*t+b*t = 0 by unfold a; ring,Real.exp_zero,mul_one]
  have cp : IsCompact (closure S) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal bd Metric.isClosed_closedBall)
  let g : Gauge n := ⟨closure S,cp,fun i => subset_closure
    ⟨0,le_rfl,1,reach_zero A,i,by simp⟩⟩
  refine ⟨g,a,neg_pos.mpr hb',?_⟩
  intro i t ht x
  let E := Single.expAt (A i) t
  have he : Reach A t E :=
    ⟨_,listed_const A i,Single.constant_flow _ ht⟩
  apply g.val_le
  apply closure_minimal _ (isClosed_le
    (continuous_id.dotProduct (continuous_const (y := E.mulVec x))).abs continuous_const)
  rintro _ ⟨s,hs,M,hm,j,rfl⟩
  have p := g.le (subset_closure (show (exp (a*(s+t)) • (M * E)) j ∈ S from
    ⟨s+t,add_nonneg hs ht,_,hm.mul he hs ht,j,rfl⟩)) x
  change |((exp (a*(s+t)) • (M * E)).mulVec x) j| ≤ _ at p
  change |((exp (a*s) • M).mulVec (E.mulVec x)) j| ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left p (exp_pos _).le)
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (exp_pos _),
    Matrix.mulVec_mulVec,smul_mul_assoc,← mul_assoc,← Real.exp_add]
  rw [show -a*t + a*(s+t) = a*s by ring]

end SwitchingUES.Supplement.PolyLyap
