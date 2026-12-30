module

public import SwitchingUES.Proof.Segment
public import SwitchingUES.Proof.Pullback

/-! Measurable pencil transitions on finite types. Reuse the exact flow and compactness proved for the switching model. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

open Scheme Tensors

theorem number_ac {x : ℝ → Vec I} (hx : Regular x) : Regular (pack x) :=
  fun _ => hx _

theorem reindex_apply (P : Matrix I I ℝ) (e : J ≃ I) (x : Vec I) :
    (P.submatrix e e).mulVec (x ∘ e) = P.mulVec x ∘ e := by
  funext j
  exact e.sum_comp (fun i => P (e j) i * x i)

namespace Pencil
variable (A : FieldOp I)

def evolve (v : Law) (t : ℝ) : Matrix I I ℝ :=
  (flow (mat A ∘ v) t).submatrix (num I) (num I)

variable {A} (h : Pencil A) {v : Law} {x : ℝ → Vec I} {t : ℝ}
include h

theorem to_motion {z : ℝ → State (Fintype.card I)} (hz : Solves (mat A ∘ v) z) :
    Motion A v (fun t => z t ∘ num I) := by
  refine ⟨fun i T ht => index_ac (hz.1 _ ht) (num I i),?_⟩
  filter_upwards [hz.2] with t ht
  intro i
  have a := index_derivative ht (num I i)
  rw [Function.comp_apply, h.action] at a
  exact a

theorem to_solves (hx : Motion A v x) : Solves (mat A ∘ v) (pack x) := by
  refine ⟨(number_ac hx.ac).ac,?_⟩
  filter_upwards [hx.der] with t ht
  apply DAt.deriv
  intro j
  obtain ⟨i,rfl⟩ := (num I).surjective j
  rw [Function.comp_apply,h.action]
  have hp (r) : pack x r ∘ num I = x r := by ext; simp [pack]
  rw [hp]
  simpa only [pack,Function.comp_apply,Equiv.symm_apply_apply] using ht i

variable [Nonempty I]

theorem solve (hv : Control v) (p : Vec I) :
    Motion A v (fun t => (evolve A v t).mulVec p) := by
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  have m := h.to_motion ((hull_cap (h.hull hv)).solves (p ∘ (num I).symm))
  have e : (p ∘ (num I).symm) ∘ num I = p := by ext; simp
  have he (t : ℝ) := reindex_apply (flow (mat A ∘ v) t) (num I) (p ∘ (num I).symm)
  simp only [e] at he
  simp_rw [← he] at m
  exact m

theorem unique (hv : Control v) (hx : Motion A v x) (ht : 0 ≤ t) :
    x t = (evolve A v t).mulVec (x 0) := by
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  have e := (hull_cap (h.hull hv)).transition.2.2 _ (h.to_solves hx) t ht
  have he := reindex_apply (flow (mat A ∘ v) t) (num I) (pack x 0)
  rw [← e] at he
  have hp (r) : pack x r ∘ num I = x r := by ext; simp [pack]
  rw [hp,hp] at he
  exact he.symm

theorem start [DecidableEq I] (hv : Control v) : evolve A v 0 = 1 := by
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  rw [evolve,(hull_cap (h.hull hv)).flow_zero,Matrix.submatrix_one_equiv]

theorem invertible [DecidableEq I] (hv : Control v) (ht : 0 ≤ t) :
    ∃ P, P * evolve A v t = 1 ∧ evolve A v t * P = 1 := by
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  let P := (flow (adjointLaw (mat A ∘ v)) t).transpose
  have he : P * flow (mat A ∘ v) t = 1 := (hull_cap (h.hull hv)).reverse ht
  exact ⟨P.submatrix (num I) (num I),
    by rw [evolve, Matrix.submatrix_mul_equiv,he,Matrix.submatrix_one_equiv],
    by rw [evolve, Matrix.submatrix_mul_equiv,mul_eq_one_comm.mp he,Matrix.submatrix_one_equiv]⟩

theorem limit (f : ℕ → {v // Control v}) :
    ∃ b : {v // Control v},
      Approaches (fun k => evolve A (f k).val) (evolve A b.val) := by
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨B,hB,p⟩ := compact_flow (F := fun k => mat A ∘ (f k).val)
    (fun k => h.hull (f k).property)
  obtain ⟨v,hv,he⟩ := h.selector hB
  refine ⟨⟨v,hv⟩, fun t ht i j => ?_⟩
  have eq : flow B t = flow (mat A ∘ v) t := by
    apply Matrix.ext_of_mulVec_single
    intro l
    have hs := (hull_cap hB).solves (Pi.single l 1)
    have hs' : Solves (mat A ∘ v) (fun r => (flow B r).mulVec (Pi.single l 1)) := by
      refine ⟨hs.1,?_⟩
      filter_upwards [hs.2,he] with r hr he
      rwa [← he]
    have hx := (hull_cap (h.hull hv)).transition.2.2 _ hs' t ht
    simpa only [(hull_cap hB).flow_zero, Matrix.one_mulVec] using hx
  have q := p t ht
  rw [eq] at q
  exact ((continuous_id.matrix_elem (num I i) (num I j)).tendsto _).comp q

theorem degree (G : Set (RingOf I)) {c : I} {σ : I → ℂ}
    (simple : ∀ v, Control v → SimpleOrbit (pulled G (evolve A v)) c σ)
    (r : ℕ) : ∃ n ≥ r, ∀ v, Control v → Good (pulled G (evolve A v)) c σ n := by
  obtain ⟨n,hn,he⟩ := uniform_grade (fun v : {v // Control v} => evolve A v.val)
    G h.limit (fun v => simple _ v.property) r
  exact ⟨n,hn,fun v hv => he ⟨v,hv⟩⟩

end Pencil
end SwitchingUES.Pencils
