module

public import SwitchingUES.Proof.PanelIdeal

/-! Exclusion of every point at infinity. Every normalized root generates a flight with recovered data on every open arc. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open MvPolynomial Tensors

variable {B} {E : EdgeSystem k} {u : Panel n}

theorem infinity (B : Setup n k) (E : EdgeSystem k) (hv : Control v) :
    NoInfinity (B.ideal E v) base := by
  intro u hu he
  by_contra hn
  have h := Lens.root_travels hu
  obtain ⟨c,X,Z,τ,p,ey,hl,he₀,hp⟩ := (h.start hv).factor hn
  obtain ⟨x,z,hx,rfl,rfl⟩ := B.U.fly hv X Z
  have hy (r : ℝ) (hr : 0 ≤ r) :
      ((Lens.point u).evolve (Pencil.evolve B.U.grid v r)).y =
        panel c (x r) (z r) τ (p.move r) := by
    rw [Lens.evolve_y,ey,hx.panel_eq hv hr]
  have hc : c = 0 ∧ x 0 = 0 ∧ z 0 = 0 := by
    rcases hp with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · change u = _ at ey
      rw [ey] at he
      change c * 1 = 0 at he
      rw [mul_one] at he
      subst c
      refine ⟨rfl,B.at_zero hp hx (by simpa using he₀) ?_⟩
      exact fun r hr hw => (h.tests hr.le).vanish (hy r hr.le) (hp.move r) hw (hx.left_ne hl hr.le)
    · have hz := ((h.start hv).axis ey hp hl).1
      refine ⟨hz,B.axis_zero hp hx (by rw [he₀,hz]; norm_num) ?_⟩
      exact fun r hr => ((h.tests hr).axis (hy r hr) (hp.move r) (hx.left_ne hl hr)).2
  exact hl (by rw [hc.1,hc.2.1,hc.2.2,lhs_zero])

structure Accepted (B : Setup n k) (E : EdgeSystem k) (v : Law)
    (p : Phase) (x : PathP n) (z : Trace) : Prop where
  circle : p.circle
  flight : Flight B.U v x z
  norm : energy (x 0) (z 0) = 1
  data : ∀ t : ℝ, 0 ≤ t → p.move t true ≠ 0 →
    ∃ c, x t = B.position (p.move t) c ∧ ∀ b, c = cx b → Valid E b

theorem Accepted.fits (h : B.Accepted E v p x z) : B.Fits p x :=
  fun t ht hw => (h.data t ht.le hw).imp fun _ e => e.1

theorem accept (hv : Control v) (h : Root (affine (B.ideal E v) base) u) :
    ∃ p x z, u = showAt (x 0) (z 0) p ∧ B.Accepted E v p x z := by
  obtain ⟨hu,hb⟩ := chart_root.mp h
  have ht := Lens.root_travels hu
  obtain ⟨X,Z,p,ey,he,hp⟩ := (ht.start hv).unit hb
  obtain ⟨x,z,hx,rfl,rfl⟩ := B.U.fly hv X Z
  refine ⟨p,x,z,ey,hp,hx,he,fun r hr hw => ?_⟩
  exact (ht.tests hr).finite (by rw [Lens.evolve_y,ey,hx.show_eq hv hr]) (hp.move r) hw

theorem orbit (B : Setup n k) (E : EdgeSystem k) (hv : Control v) :
    SingleOrbit (affine (B.ideal E v) base) (complexSigns signs) := by
  intro u w hu hw
  obtain ⟨p,x,z,rfl,hx⟩ := accept hv hu
  obtain ⟨q,y,t,rfl,hy⟩ := accept hv hw
  obtain ⟨hp,he⟩ := B.compare hy.circle hx.circle hy.flight hx.flight hy.fits hx.fits
  obtain ⟨a,b⟩ := he 0 le_rfl
  rw [a,b]
  rcases hp with rfl|rfl
  · exact .inl rfl
  · exact .inr (funext (signs_flip _ _ _))

end Setup
end SwitchingUES.Waves
