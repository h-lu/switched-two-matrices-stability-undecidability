module

public import SwitchingSupplement.Proof.IndexRows
public import SwitchingSupplement.Proof.TagCode

/-! Uniform computation of the free column dynamics, including the shared sum and every driven plane. -/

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

set_option synthInstance.maxSize 1024

abbrev StateAt (d : ℕ) := Column.Space (d+1) (H.I d) (H.J d)
abbrev RowsAt (d : ℕ) := Column.Out (d+1) (H.J d) (H.O d)

theorem stateList : Uniform.Listed (StateAt H) := by
  have j := H.listJ.sum (.fixed Unit)
  have k := H.listJ.sum ((Uniform.Listed.fixed Unit).sum (.fixed Bool))
  exact (H.listI.sum j).sum ((Uniform.Listed.fin C.main.natSucc).prod
    (H.listI.sum (H.listI.sum k)))

theorem rowsList : Uniform.Listed (RowsAt H) := by
  have j := H.listJ.sum (.fixed Unit)
  have k := H.listJ.sum ((Uniform.Listed.fixed Unit).sum
    ((Uniform.Listed.fixed Bool).sum (.fixed Unit)))
  exact (H.listO.sum j).sum ((Uniform.Listed.fin C.main.natSucc).prod
    (H.listO.sum (H.listO.sum k)))

variable {x : ∀ z, Vec (StateAt H (d z))}

theorem amp (hξ : C ξ) (hs : AV s) (hl : M l) :
    Al fun z => κ (ξ z) (s z) (l z) :=
  Al.one.add ((Al.rat hξ).mul (hs.use hl))

theorem xpx (hx : AV x) : AV (fun z => x z ∘ px) :=
  hx.get Uniform.base Uniform.index.inl.inr.inl

theorem xzx (hx : AV x) : Al (fun z => x z zx) := hx.use (M.const ()).inr.inr.inl

theorem xrr (hx : AV x) (hl : M l) :
    AV fun z => x z ∘ rr (l z) :=
  hx.get Uniform.base ((hl.restrict Uniform.base).tuple Uniform.index.inr.inr.inr.inr).inr

theorem xzy (hx : AV x) (hl : M l) : Al fun z => x z (zy (l z)) :=
  hx.use (hl.tuple (M.const ()).inl.inr.inr.inr).inr

theorem field {w : ∀ z, Vec (H.J (d z))} {a : X → ℝ} (hd : C d)
    (hv : Al v) (hw : AV w) (ha : Al a) :
    AV fun z => (H.detector (d z)).U.drive (v z) (w z) (a z) :=
  Harmonic.drive (H.D.tuned.freq.via (hd.over.comp Uniform.base)) (hw.via Uniform.base)
    (ha.via Uniform.base) (hv.via Uniform.base) Uniform.index

theorem sensor {w : ∀ z, Vec (H.J (d z))} (hd : C d) (hw : AV w) :
    Al fun z => (H.detector (d z)).U.obs (w z) :=
  Harmonic.obs (U := fun z => (H.D.B (d z)).U) (H.D.tuned.count.restrict hd.over) hw

theorem turns (hd : C d) (hl : M l) {r : X → Vec Bool} (hr : AV r) {b : X → Bool} (hb : M b) :
    Al fun z => spin ((H.detector (d z)).freq (l z)) (r z) (b z) := by
  have f := H.cFreq hd hl
  exact Al.choose hb.bool (f.mul (hr.use (M.const false))) (f.mul (hr.use (M.const true))).neg

theorem block_move (hd : C d) (hξ : C ξ) (hs : AV s) (hv : Al v) (hx : AV x) (hl : M l) :
    AV fun z => move (H.detector (d z)) (ξ z) (s z) (v z) (x z) ∘ block (l z) := by
  have b : AV (fun z => x z ∘ ty (l z)) :=
    hx.get Uniform.base ((hl.restrict Uniform.base).tuple Uniform.index.inl).inr
  have c : AV (fun z => x z ∘ th (l z)) :=
    hx.get Uniform.base ((hl.restrict Uniform.base).tuple Uniform.index.inl.inr).inr
  have p : AV (fun z => x z ∘ py (l z)) :=
    hx.get Uniform.base ((hl.restrict Uniform.base).tuple Uniform.index.inl.inr.inr).inr
  have z := xzy H hx hl
  have r := xrr H hx hl
  apply AV.sum
  · simp only [Function.comp_apply,block,move,Sum.elim_inr,Sum.elim_inl]
    exact H.cK.act hd.over hv b
  apply AV.sum
  · simp only [Function.comp_apply,block,move,Sum.elim_inr,Sum.elim_inl]
    exact H.cK.act hd.over hv c
  apply AV.sum
  · exact field H hd hv p z
  apply AV.sum
  · exact (((hv.mul (sensor H hd p)).neg.add (hv.mul (r.use (M.const false))))).via Uniform.base
  have a := (hv.mul z).add (((amp hξ hs hl).mul hv).mul (xzx H hx))
  have u := Uniform.base (I := fun _ : X => Bool)
  exact (turns H (hd.restrict u) (hl.restrict u) (r.via u) Uniform.index).sub
    (Al.choose Uniform.index.bool Al.zero (a.via u))

theorem free_move (hd : C d) (hξ : C ξ) (hs : AV s) (hv : Al v) (hx : AV x) :
    AV fun z => move (H.detector (d z)) (ξ z) (s z) (v z) (x z) := by
  apply AV.sum
  · have a : AV fun z => x z ∘ tx := hx.get Uniform.base Uniform.index.inl.inl
    apply AV.sum
    · exact H.cK.act hd.over hv a
    apply AV.sum
    · exact field H hd hv (xpx H hx) (xzx H hx)
    have r := (Uniform.Listed.fin hd.natSucc).add (v := fun z i => x z (rr i false))
      (hx.get Uniform.base (Uniform.index.tuple (M.const false).inr.inr.inr.inr).inr)
    exact ((hv.mul (sensor H hd (xpx H hx))).neg.add (hv.mul r)).via Uniform.base
  apply AV.prod
  exact block_move H (hd.restrict Uniform.base) (hξ.restrict Uniform.base) (hs.via Uniform.base)
    (hv.via Uniform.base) (hx.via Uniform.base) Uniform.index

end SwitchingUES.Supplement.Compute
