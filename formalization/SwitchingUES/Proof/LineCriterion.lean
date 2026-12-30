module

public import SwitchingUES.Proof.Energy
public import SwitchingUES.Proof.Uniform

/-! Specialization of the dynamics and sign classification to the single-entry form. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

namespace Line

variable (L : Line) {loss : State L.order → ℝ}

/-- Exactly the zero-output motion condition at a given matrix law, without normalization. -/
def undamped (loss : State L.order → ℝ) (B : ℝ → Mat L.order ℝ) : Prop :=
  ∃ x, Solves B x ∧ x 0 ≠ 0 ∧ ∀ t, 0 ≤ t → loss (x t) = 0

theorem contact_iff (hs : s ∈ Icc (0:ℝ) 1)
    (hd : (L.quad s hs).Dissipates (L.pair s) loss) :
    ¬ UES (L.pair s) ↔ ∃ B, Hull (L.pair s) B ∧ L.undamped loss B := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  rw [Quad.ues_iff_no_contact hd.contractive,not_not]
  exact exists_congr fun _ => and_congr_right fun hb => hd.lossless_iff hb

theorem dynamics_of (hs : s ∈ Icc (0:ℝ) 1)
    (hd : (L.quad s hs).Dissipates (L.pair s) loss)
    (hp : ∀ B, Hull (L.pair s) B → Periodic B → ¬L.undamped loss B) : L.dynamics s := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  have hc := hd.contractive
  have hn (B) (hb : Hull (L.pair s) B) (e : Periodic B) :
      ¬(L.quad s hs).Lossless B :=
    fun h => hp B hb e ((hd.lossless_iff hb).mp h)
  exact ⟨⟨_,has_growth _,hc.nonpositive,ues_iff _⟩,(L.quad s hs).pos,hc,
    fun _ hb e => Quad.periodic_decay hc hb e (hn _ hb e),fun h => Quad.witness hc h hn⟩

end Line
end SwitchingUES
