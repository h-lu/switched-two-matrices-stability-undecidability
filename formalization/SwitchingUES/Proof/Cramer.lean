module

public import SwitchingUES.Proof.LocalAC

/-! Local absolute continuity of a recovered coefficient vector for any full column rank moving matrix. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Matrix

variable {I J : Type}

theorem CReg.prod (s : Finset J) (f : J → Trace) (h : ∀ j, CReg (f j)) :
    CReg (fun t => ∏ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _).mul ih

variable [Fintype J] [DecidableEq J]

theorem CReg.det {M : ℝ → Matrix J J ℂ} (h : ∀ i j, CReg (fun t => M t i j)) :
    CReg (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  apply CReg.sum
  intro σ
  exact (CReg.prod _ _ fun _ => h _ _).scale _

theorem CReg.minor {M : ℝ → Matrix I J ℂ} (h : ∀ i j, CReg (fun t => M t i j)) (r : J → I) :
    CReg (fun t => Waves.minor r (M t)) :=
  CReg.det (M := fun t => pick r (M t)) (fun i j => h (r i) j)

theorem CReg.nums {M : ℝ → Matrix I J ℂ} (h : ∀ i j, CReg (fun t => M t i j))
    {x : ℝ → I → ℂ} (hx : ∀ i, CReg (fun t => x t i)) (r : J → I) (j : J) :
    CReg (fun t => Waves.nums r (M t) (x t) j) := by
  simp only [Waves.nums,cramer_apply]
  apply CReg.det
  intro a b
  by_cases e : b = j
  · subst b; simp only [updateCol_self,Function.comp_apply]; exact hx _
  simp only [updateCol_ne e]
  exact h _ _

theorem local_solution [Fintype I] {M : ℝ → Matrix I J ℂ}
    {x : ℝ → I → ℂ} {t : ℝ} (ht : 0 < t)
    (h : ∀ i j, CReg (fun r => M r i j)) (hx : ∀ i, CReg (fun r => x r i))
    (hi : Function.Injective (M t).mulVec)
    (he : ∀ᶠ r in 𝓝 t, ∃ a, x r = (M r).mulVec a) :
    ∃ c : ℝ → J → ℂ, (∀ j, LocalAC t (fun r => c r j)) ∧
      ∀ᶠ r in 𝓝 t, x r = (M r).mulVec (c r) := by
  obtain ⟨e,hs⟩ := full_rows hi
  refine ⟨fun r => solveMinor e (M r) (x r),fun j =>
    (CReg.minor h e).ratio (CReg.nums h hx e j) ht hs,?_⟩
  filter_upwards [he,((CReg.minor h e).at_pos ht).eventually_ne hs] with r ho hr
  obtain ⟨a,ha⟩ := ho
  rw [ha,solve_minor hr]

end SwitchingUES.Waves
