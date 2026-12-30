module

public import SwitchingUES.Proof.Orbit

/-! Every normalized first variation vanishes. This discharges the full single-orbit regularity criterion, for each admissible input. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open MvPolynomial Tensors

theorem first_zero (E : EdgeSystem k) (hv : Control v) :
    Simple (affine (B.ideal E v) base) := by
  intro u hu δ hd hk
  obtain ⟨p,x,z,rfl,hx⟩ := accept hv hu
  let L : Lens n := ⟨_,δ,hd⟩
  have ha : L.Travels B E v :=
    ⟨(chart_root.mp hu).1,fun f hf => hk _ (Ideal.mem_sup_left hf)⟩
  have hb : L.d base = 0 := by
    have e := hk (X base - 1) (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    have e₁ : δ 1 = 0 := by simpa using hd.const 1
    change δ (X base) = 0
    rw [← sub_add_cancel (X base) 1,hd.add,e,e₁,zero_add]
  obtain ⟨Y,W,a,he⟩ := (ha.start hv).first (x := x 0) (z := z 0) rfl hx.circle hb
  obtain ⟨y,w,hy,rfl,rfl⟩ := B.U.fly hv Y W
  have hg : B.Varies p x y a := by
    intro r hr hw
    apply (ha.tests hr.le).varies _ (hx.circle.move r) hw (w := w r)
    · rw [Lens.evolve_d,he,hx.flight.derivative_eq hy hv hr.le]
    · exact hx.flight.show_eq hv hr.le _
  obtain ⟨hz,hy,hw⟩ := B.simple hx.circle hx.flight hy hx.fits hg
  intro i
  change L.d i = 0
  rw [he,hz,hy,hw,Lens.derivative,panel,panel,lhs_zero,zero_smul,rhs_zero]
  simp [square]

theorem regularity (E : EdgeSystem k) (hv : Control v) :
    SimpleOrbit (B.ideal E v) base (complexSigns signs) :=
  ⟨B.infinity E hv,B.first_zero E hv,B.orbit E hv,signs_sq,signs_base⟩

end Setup
end SwitchingUES.Waves
