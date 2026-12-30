module

public import SwitchingUES.Proof.Lossless
public import SwitchingUES.Proof.PolynomialGraph

/-! Recovering the line assertions from zero-output equations for the free coordinates. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Core
variable (G : Core I D) {s : ℝ}

theorem ues (hs : s ∈ Icc (0:ℝ) 1) :
    ¬ UES (G.scheme.line.pair s) ↔ ∃ v, Control v ∧ G.Free s v := by
  rw [G.scheme.line.contact_iff hs (G.dissipation hs)]
  constructor
  · rintro ⟨B,hb,h⟩
    obtain ⟨hv,he⟩ := G.scheme.read_control hs hb
    exact ⟨_,hv,G.decode hs he h⟩
  · rintro ⟨v,hv,hf⟩
    exact ⟨_,G.scheme.control_hull s hv,G.encode hf⟩

theorem dynamics (hs : s ∈ Icc (0:ℝ) 1)
    (hp : ∀ v, Control v → G.Free s v → ¬ Repeats v) :
    G.scheme.line.dynamics s := by
  apply G.scheme.line.dynamics_of hs (G.dissipation hs)
  intro B hb hper h
  obtain ⟨hv,he⟩ := G.scheme.read_control hs hb
  exact hp _ hv (G.decode hs he h) (G.scheme.repeats_of_periodic hper _)

end Core
end SwitchingUES.Pencils
