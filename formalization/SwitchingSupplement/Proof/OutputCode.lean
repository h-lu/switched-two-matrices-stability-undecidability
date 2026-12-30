module

public import SwitchingSupplement.Proof.ColumnCode
public import SwitchingSupplement.Proof.Sparse
public import SwitchingSupplement.Proof.SkewChange

/-! Uniform computation of the entire one-column and fixed-projection constructions from the same detector design. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Compute


open Pencils Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable (H : Lift.Design) {X : Type} [Context X] {d : X → ℕ}
  {s : ∀ z, Point (d z+1)} {ξ : X → ℚ} {v : X → ℝ}
  {l : ∀ z, Fin (d z+1)}

open Column
open scoped Classical

set_option synthInstance.maxSize 1024

variable {x : ∀ z, Vec (StateAt H (d z))}

theorem key_move (hd : C d) (hξ : C ξ) (hx : AV x) :
    AV fun z => warp (H.detector (d z)) (ξ z) (x z) := by
  have b := Uniform.base (I := fun z => StateAt H (d z))
  have j := Uniform.index (I := fun z => StateAt H (d z))
  have h := Al.choose (j.eq (H.cKey.restrict (hd.over.comp b)).inl.inl)
    (((Al.rat hξ).via b).mul hx) hx
  exact h.congr fun z => by
    by_cases a : z.2 = key (H.detector (d z.1))
    · simp only [warp, key, tx] at a ⊢; rw [a]; simp
    simp only [warp,key,tx] at a ⊢; simp [a]

theorem cX (hd : C d) {w : ∀ z, Vec (Column.X (H.I (d z)) (H.J (d z)))} (hw : AV w) :
    AV fun z j => checkX (H.detector (d z)) j (w z) := by
  have a : AV fun z => w z ∘ Sum.inl := hw.get Uniform.base Uniform.index.inl
  apply AV.sum
  · simp only [checkX,Sum.elim_inl]
    exact H.cC.act hd.over a
  apply AV.sum
  · have r := Uniform.base (I := fun z => H.J (d z))
    have j := Uniform.index (I := fun z => H.J (d z))
    have b := (Uniform.Listed.fin (hd.natSucc.restrict r)).add
      (v := fun t l => (H.detector (d t.1)).E l (w t.1 ∘ Sum.inl) t.2)
      ((H.cE (hd.restrict (r.comp Uniform.base)) (a.via (r.comp Uniform.base)) Uniform.index).use
        (j.restrict Uniform.base))
    exact (hw.get r j.inl.inr).sub (Al.add (H.cP hd a) b)
  exact ((hw.use (M.const ()).inr.inr).sub (H.cZ hd a)).via Uniform.base

theorem cY (hd : C d) (hξ : C ξ) {w : ∀ z, Vec (Column.Y (H.I (d z)) (H.J (d z)))}
    (hw : AV w) (hl : M l) :
    AV fun z j => checkY (H.detector (d z)) (ξ z) (l z) j (w z) := by
  have a : AV fun z => w z ∘ Sum.inl := hw.get Uniform.base Uniform.index.inl
  have b : AV fun z => w z ∘ Sum.inr ∘ Sum.inl := hw.get Uniform.base Uniform.index.inl.inr
  apply AV.sum
  · simp only [checkY,Sum.elim_inl]; exact H.cC.act hd.over a
  apply AV.sum
  · simp only [checkY,Sum.elim_inr,Sum.elim_inl]; exact H.cC.act hd.over b
  apply AV.sum
  · exact (hw.get Uniform.base Uniform.index.inl.inr.inr).sub (Al.sub (H.cE hd a hl) (H.cP hd b))
  apply AV.sum
  · exact ((hw.use (M.const ()).inl.inr.inr.inr).sub (H.cZ hd b).neg).via Uniform.base
  apply AV.sum
  · exact (hw.get Uniform.base Uniform.index.inr.inr.inr.inr).sub (H.cR hd a hl)
  exact ((H.cD₀ hd b).sub ((H.cD₀ hd a).add ((Al.rat hξ).mul (H.cD hd a hl)))).via Uniform.base

theorem cChecks (hd : C d) (hξ : C ξ) (hx : AV x) :
    AV fun z j => check (H.detector (d z)) (ξ z) j (x z) := by
  apply AV.sum
  · exact cX H hd (w := fun z => x z ∘ Sum.inl) (hx.get Uniform.base Uniform.index.inl)
  apply AV.prod
  have r := Uniform.base (I := fun z => Fin (d z+1))
  exact cY H (hd.restrict r) (hξ.restrict r)
    (w := fun t => x t.1 ∘ block t.2)
    (hx.get (r.comp Uniform.base) ((Uniform.index.restrict Uniform.base).tuple Uniform.index).inr)
    Uniform.index

theorem column (hd : C d) (hξ : C ξ) :
    CircuitCode (fun z => Column.body (H.detector (d z)) (ξ z)) := by
  refine ⟨(rowsList H).via hd.over,?_⟩
  intro Y _ r s v hr hs hv
  have u := hd.restrict hr
  have q := hξ.restrict hr
  refine ⟨fun hx => free_move H u q hs hv hx,⟨?_⟩⟩
  intro Z _ w y hw hy
  exact cChecks H (u.restrict hw) (q.restrict hw)
    (key_move H (u.restrict hw) (q.restrict hw) hy)

theorem plane (hd : C d) :
    CircuitCode (fun z => Plane.body (H.detector (d z))) := by
  refine ⟨(H.listO.via hd.over).sum (.fin hd.natSucc),?_⟩
  intro Y _ r s v hr hs hv
  have u := hd.restrict hr
  refine ⟨fun hx => H.cK.act u.over hv hx,⟨?_⟩⟩
  intro Z _ w y hw hy
  have b := u.restrict hw
  apply AV.sum
  · exact H.cC.act b.over hy
  have a := Uniform.base (I := fun z => Fin (d (r (w z))+1))
  exact (hv.via (hw.comp a)).mul ((H.cD (b.restrict a) (hy.via a) Uniform.index).sub
    ((hs.get (hw.comp a) Uniform.index).mul ((H.cD₀ b hy).via a)))

end SwitchingUES.Supplement.Compute
