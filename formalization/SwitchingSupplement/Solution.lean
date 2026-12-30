module

public import SwitchingSupplement.Proof.Decision
public import SwitchingSupplement.Proof.Propagation
public import SwitchingSupplement.Proof.Metzler

@[expose] public noncomputable section

open Set

namespace SwitchingUES.Supplement

/-- Theorem B, p. 2, and Corollary 12.1, pp. 32–33. The one-column
master at p = 1 is the line of Theorem A, before any slab substitution.
The same line and norm occur in all three obstructions. -/
theorem theoremB_and_cutoff :
    (∀ p : ℕ, 1 ≤ p →
      (∀ K : Set (Point p), ZeroRegion K ↔ ∃ e, K = closedAt p e) ∧
      (∀ U : Set (Point p), StableRegion U ↔ ∃ e, U = printedOpen p e)) ∧
    (∃ F : Masters, Effective F OneColumn ∧
      ∃ L : Line, F 0 = lineTable L ∧ LineOfA L ∧
        (∀ s ∈ Icc (0 : ℝ) 1, StrictOnIntervals (L.pair s) (L.normAt s)) ∧
        NoUpperBound L (horizons L) ∧ NoUpperBound L (degrees L) ∧ NoGapBound L) ∧
    (∃ G : Masters, Effective G FixedProjection) ∧
    (∃ H : Masters, Effective H PositivePair) := by
  obtain ⟨H⟩ := Lift.design
  obtain ⟨F,hF,L,hL⟩ := Compute.first H
  exact ⟨hF.classes,⟨F,hF,L,hL⟩,Compute.second H,Compute.third H⟩

/-- Theorem C, pp. 2–3. Relative-interior propagation, the joint sign
implication, and the realization of every union of closed faces. -/
theorem theoremC :
    ∀ p : ℕ, ∀ P : Set (Point p), Polytope P →
      (∀ m n : ℕ, 0 < m → 0 < n → ∀ A : Table p m n ℝ, RankOneOn P A → Propagation P A) ∧
      (∀ Z : Set (Point p), FaceUnion P Z → FaceRealization P Z) := by
  intro p P hP
  exact ⟨fun _ _ hm hn _ hA => Rank.propagate hP hm hn hA,
    fun _ hZ => Faces.realize hP hZ⟩

/-- Introduction, p. 2. The one-mode spectral criterion and decidability,
including rejection of malformed words. Two is the least positive mode
count for which even a decider restricted to legal inputs is impossible. -/
theorem twoModesMinimal :
    (∀ n : ℕ, 0 < n → ∀ Q : Mat n ℚ,
      let M := Q.map (fun q => (q : ℝ))
      UES (fun _ : Fin 1 => M) ↔ ¬ BadRoot M) ∧
    ComputablePred (fun b : Bits => ∃ a : Input, a.bits = b ∧ a.modes = 1 ∧ UES a.real) ∧
    IsLeast {m : ℕ | 0 < m ∧ ¬ DecidesUES m} 2 := by
  refine ⟨?_,Single.decidable_language,Single.least⟩
  intro n hn Q
  let : NeZero n := ⟨hn.ne'⟩
  exact Single.spectral_test _

end SwitchingUES.Supplement
