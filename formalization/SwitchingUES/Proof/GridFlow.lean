module

public import SwitchingUES.Proof.PlanePencil

/-! Product and tangent transport under the same measurable control. The complex transition acts on both factors without a choice of real structure. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors
variable {n : ℕ} {U : Bank n} {v : Law} {x y : PathP n} {z w : Trace} {t : ℝ}

theorem clock_duo (τ : ℂ) (p : Phase) (v : Law) :
    Duo tick v (fun t => rhs τ (p.move t)) := by
  have ht (j : RightIx) : CReg (fun t => rhs τ (p.move t) j) := by
    cases j
    · exact .const _
    · exact .signal _
  constructor
  · refine ⟨fun j => (ht j).re,Eventually.of_forall fun t => ?_⟩
    rintro (_|(_|_))
    · exact hasDerivAt_const t τ.re
    · simpa [tick,reVec] using real_der (p.der t false)
    · exact real_der (p.der t true)
  · refine ⟨fun j => (ht j).im,Eventually.of_forall fun t => ?_⟩
    rintro (_|(_|_))
    · exact hasDerivAt_const t τ.im
    · simpa [tick,imVec] using imag_der (p.der t false)
    · exact imag_der (p.der t true)

theorem Flight.panel_duo (hx : Flight U v x z) (h τ : ℂ) (p : Phase) :
    Duo U.grid v (fun r => panel h (x r) (z r) τ (p.move r)) :=
  Duo.kron U.left_aff tick_aff (hx.duo h) (clock_duo τ p v)

theorem Flight.panel_eq (hx : Flight U v x z) (hv : Control v) (ht : 0 ≤ t) (h τ : ℂ) (p : Phase) :
    translate (Pencil.evolve U.grid v t) (panel h (x 0) (z 0) τ p) =
      panel h (x t) (z t) τ (p.move t) := by
  simpa only [Phase.start] using Duo.unique U.grid_aff hv (hx.panel_duo h τ p) ht

theorem Flight.show_eq (hx : Flight U v x z) (hv : Control v) (ht : 0 ≤ t) (p : Phase) :
    translate (Pencil.evolve U.grid v t) (showAt (x 0) (z 0) p) =
      showAt (x t) (z t) (p.move t) := hx.panel_eq hv ht 1 1 p

theorem Flight.derivative_eq (hx : Flight U v x z) (hy : Flight U v y w)
    (hv : Control v) (ht : 0 ≤ t) (p : Phase) (a : ℂ) :
    translate (Pencil.evolve U.grid v t) (Lens.derivative (x 0) (z 0) p (y 0) (w 0) a) =
      Lens.derivative (x t) (z t) (p.move t) (y t) (w t) a := by
  rw [Lens.derivative,translate_add,hy.panel_eq hv ht,hx.panel_eq hv ht,
    Phase.move_scale,Phase.move_vel]; rfl

theorem Flight.left_ne (hx : Flight U v x z) {h : ℂ}
    (hn : lhs h (x 0) (z 0) ≠ 0) (ht : 0 ≤ t) :
    lhs h (x t) (z t) ≠ 0 := by
  intro e
  have hz : h = 0 := congrFun e none
  have he := hx.vanish ht (funext fun i => congrFun e (cell i)) (congrFun e zcell) 0 le_rfl
  exact hn (by rw [he.1,he.2,hz,lhs_zero])

end SwitchingUES.Waves
