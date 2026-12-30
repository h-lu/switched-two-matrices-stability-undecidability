module

public import SwitchingSupplement.Proof.ChooseLift

/-! The third master algorithm. Select a single rational strictly Metzler pair for each parameter dimension, then use the same slab transformation. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Compute


open SwitchingUES.Supplement.Uniform FeedbackProof FeedbackProof.Eff SwitchingUES.Supplement.Positive

set_option synthInstance.maxSize 1024
variable (H : Lift.Design) (N : Numbering (LayoutAt H))

def anchorAt (d : ℕ) : Fin (N.size d) := N.e d (Tag.orig (Column.key (H.detector d)))
def unlifted (d : ℕ) : ℚ → Point (d+1) → Family 2 (N.size d) := Column.raw (H.detector d) (N.e d)

theorem anchorCode : M (anchorAt H N) := N.apply Over.id H.cKey.inl.inl.inl

theorem unliftedCode {X : Type} [Context X] {d : X → ℕ} {ξ : X → ℚ} (u : C d) (v : C ξ) :
    FamilyCode (fun x => N.size (d x)) (fun x => unlifted H N (d x) (ξ x)) := by
  change FamilyCode (fun x => N.size (d x)) (fun x s =>
    (Column.pair (H.detector (d x)) (N.e (d x)) 0 (ξ x)).eval s)
  simp_rw [Column.pair_eq]
  exact (column H u v).coded (N.via u.over) (ω := fun _ => 0) (C.const 0)

theorem found (d : ℕ) : ∃ b, passes (anchorAt H N d) (unlifted H N d) b := by
  let : NeZero (N.size d) := ⟨(Column.order (N.e d)).ne'⟩
  obtain ⟨l,a,ξ,V,W,B,u⟩ := has_lift (H := unlifted H N d)
    (Column.fixed_limit _ _) (Column.splits _ (N.e d) (H.spec d)) (Column.continuous_pair _ _)
  exact codes a u

theorem findData :
    ∃ b : ℕ → Plan, C b ∧ ∀ d, passes (anchorAt H N d) (unlifted H N d) (b d) := by
  apply Uniform.select _ (found H N)
  have g := C.attempt Plan
  exact (tested (H := fun z : Trial => unlifted H N z.1) g
    (unliftedCode H N C.dim g.fst) C.dim.natSucc ((anchorCode H N).restrict C.dim.over)).semi

def metzler (b : ℕ → Plan) : Masters := fun d =>
  lifted (Column.pair (H.detector d) (N.e d) 0 (b d).1) (Nat.zero_lt_succ (b d).2.1)
    (Positive.P (N.size d) (b d)) (Positive.R (N.size d) (b d)) (Positive.Q (b d))

theorem metzler_code {b : ℕ → Plan} (h : C b) : PairCode (metzler H N b) := by
  change FamilyCode (fun d => width (b d)) (fun d s => (metzler H N b d).eval s)
  have eq (d : ℕ) (s : Point (d+1)) : (metzler H N b d).eval s =
      adjust (castM (Positive.P (N.size d) (b d))) (castM (Positive.R (N.size d) (b d)))
        (castF (Positive.Q (b d))) (unlifted H N d (b d).1 s) :=
    evaluation (Column.pair (H.detector d) (N.e d) 0 (b d).1) (Nat.zero_lt_succ (b d).2.1)
      (Positive.P (N.size d) (b d)) (Positive.R (N.size d) (b d)) (Positive.Q (b d)) s
  simp_rw [eq]
  exact cAdjust (unliftedCode H N C.main h.fst) (data N.size h)

include H in
theorem third : ∃ G : Masters, Effective G PositivePair := by
  obtain ⟨D⟩ := (layoutList H).number
  obtain ⟨b,c,h⟩ := findData H D
  refine ⟨metzler H D b,effective_of_master PositivePair.rescale
    (C.root.mp (cBits C.main.natSucc (metzler_code H D c))) ?_⟩
  intro d
  have u := h d
  exact lift_spec _ _ _ _ (Column.realizes (D.e d) 0 _ (H.spec d) u.scale)
    (Column.rank _ _ _ _) u.row u.inverse u.strict

end SwitchingUES.Supplement.Compute
