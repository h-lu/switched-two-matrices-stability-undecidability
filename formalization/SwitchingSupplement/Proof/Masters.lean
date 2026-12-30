module

public import SwitchingSupplement.Proof.ChooseSpin
public import SwitchingSupplement.Proof.CommonLine
public import SwitchingSupplement.Proof.Classify

/-! The first two effective master families. The one-column construction supplies the same line and norm for all three cutoff obstructions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Compute


open SwitchingUES.Supplement.Uniform Dynamics FeedbackProof FeedbackProof.Eff
open scoped Classical

set_option synthInstance.maxSize 1024

variable (H : Lift.Design)

abbrev LayoutAt (d : ℕ) := Tag.Full (StateAt H d) (RowsAt H d)
abbrev PlaneAt (d : ℕ) := Plane.All (d+1) (H.I d) (H.O d)

theorem layoutList : Uniform.Listed (LayoutAt H) := fullList (stateList H) (rowsList H)

theorem planeList : Uniform.Listed (PlaneAt H) :=
  fullList H.listI (H.listO.sum (.fin C.main.natSucc))

theorem sparse_code (N : Numbering (LayoutAt H)) {ξ : ℕ → ℚ} (hξ : C ξ)
    {ω : ∀ d, Tag.Z (RowsAt H d) → ℚ} (w : RV ω) :
    PairCode fun d => Column.pair (H.detector d) (N.e d) (ω d) (ξ d) := by
  change FamilyCode N.size (fun d s => (Column.pair (H.detector d) (N.e d) (ω d) (ξ d)).eval s)
  simp_rw [Column.pair_eq]
  exact (column H C.main hξ).coded N w

theorem plane_code (N : Numbering (PlaneAt H))
    {ω : ∀ d, Tag.Z (Plane.Out (d+1) (H.O d)) → ℚ} (w : RV ω) :
    PairCode fun d => Plane.pair (H.detector d) (N.e d) (ω d) := by
  change FamilyCode N.size (fun d s => (Plane.pair (H.detector d) (N.e d) (ω d)).eval s)
  simp_rw [Plane.pair_eq]
  exact (plane H C.main).coded N w

include H in
theorem first : ∃ F : Masters, Effective F OneColumn ∧
    ∃ L : Line, F 0 = lineTable L ∧ LineOfA L ∧
      (∀ s ∈ Icc (0 : ℝ) 1, StrictOnIntervals (L.pair s) (L.normAt s)) ∧
      NoUpperBound L (horizons L) ∧ NoUpperBound L (degrees L) ∧ NoGapBound L := by
  obtain ⟨N⟩ := (layoutList H).number
  have h (d : ℕ) : (0 : Point (d+1)) ∈ cube (d+1) := ⟨le_rfl,fun _ => zero_le_one⟩
  obtain ⟨ω,w,r⟩ := select_spin (column H C.main (C.const (1:ℚ))) N
    (fun d => column_pattern (H.detector d) 1)
    (fun d => ⟨_,_,_,Column.balanced _ (by norm_num) (h d),Column.circuit (H.spec d) one_ne_zero⟩)
  let F : Masters := fun d => Column.pair (H.detector d) (N.e d) (ω d) 1
  refine ⟨F,?_,Column.cutoff H (N.e 0) (ω 0)⟩
  have g : PairCode F := sparse_code H N (C.const 1) w
  refine effective_of_master OneColumn.rescale (C.root.mp (cBits C.main.natSucc g)) ?_
  intro d
  refine ⟨Column.realizes _ _ _ (H.spec d) (by norm_num),Column.one_column _ _ (H.spec d) ?_⟩
  intro s hs
  rw [Column.pair_eq]
  exact r d s hs

include H in
theorem second : ∃ G : Masters, Effective G FixedProjection := by
  obtain ⟨N⟩ := (planeList H).number
  obtain ⟨ω,w,r⟩ := select_spin (plane H C.main) N (fun d => plane_pattern (H.detector d))
    (fun d => ⟨_,_,_,Plane.balanced _ _,Plane.circuit (H.spec d)⟩)
  let G : Masters := fun d => Plane.pair (H.detector d) (N.e d) (ω d)
  have g : PairCode G := plane_code H N w
  refine ⟨G,effective_of_master FixedProjection.rescale (C.root.mp (cBits C.main.natSucc g)) ?_⟩
  intro d
  refine ⟨Plane.realizes _ _ (H.spec d),Plane.fixed_projection _ _ (H.spec d) ?_⟩
  intro s hs
  rw [Plane.pair_eq]
  exact r d s hs

end SwitchingUES.Supplement.Compute
