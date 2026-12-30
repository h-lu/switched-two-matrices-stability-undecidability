module

public import SwitchingUES.Proof.Array

/-! Factorization in a nonzero entry. A normalized rank-one point has only factor variations, and the clock variation is angular. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Tensors MvPolynomial
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {p q : Phase}
namespace Lens
variable {L : Lens n} {x : Ax n → ℂ} {z τ h : ℂ}


theorem Accept.factor (ha : L.Accept B E) (hn : L.y ≠ 0) :
    ∃ (h : ℂ) (x : Ax n → ℂ) (z τ : ℂ) (p : Phase),
      L.y = panel h x z τ p ∧ lhs h x z ≠ 0 ∧ energy x z = h^2 ∧
        ((τ = 1 ∧ p.circle) ∨ (τ = 0 ∧ p.axis)) := by
  have pivot (i : LeftIx n) (j : RightIx) (e : L.y (i,j) ≠ 0) :
      ∃ p : Phase, ∃ τ, L.y = panel (L.y (none,j)) (fun a => L.y (cell a,j))
          (L.y (zcell,j)) τ p ∧
        (lhs (L.y (none,j)) (fun a => L.y (cell a,j)) (L.y (zcell,j))) ≠ 0 ∧
        τ = L.y (i,none) / L.y (i,j) ∧
        rhs τ p j = 1 ∧ p false ^ 2 + p true ^ 2 = τ^2 := by
    let r (b : RightIx) := L.y (i,b) / L.y (i,j)
    refine ⟨strip r,r none,?_,?_,rfl,by rw [rhs_eq]; exact div_self e,?_⟩
    · change L.y = square (lhs (left L.y j none) (left L.y j ∘ cell) (left L.y j zcell))
        (rhs (r none) (strip r))
      rw [lhs_eq,rhs_eq]
      funext ⟨a,b⟩
      change L.y (a,b) = L.y (a,j) * (L.y (i,b) / L.y (i,j))
      rw [← mul_div_assoc,eq_div_iff e]
      exact (ha.cross a i b j).1
    · change lhs (left L.y j none) (left L.y j ∘ cell) (left L.y j zcell) ≠ 0
      rw [lhs_eq]
      exact fun hz => e (congrFun hz i)
    · simp only [strip,r,div_pow,← add_div,(ha.slice_clock i).1]
  by_cases he : ∃ i, L.y (i,none) ≠ 0
  · obtain ⟨i,hi⟩ := he
    obtain ⟨p,τ,hp,hl,_,hr,hq⟩ := pivot i none hi
    change τ = 1 at hr
    exact ⟨_,_,_,_,_,hp,hl,ha.slice_energy _,Or.inl ⟨hr,by simpa [Phase.circle,hr] using hq⟩⟩
  push Not at he
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hn
  obtain ⟨p,τ,hp,hl,ht,hr,hq⟩ := pivot i j hij
  rw [he,zero_div] at ht
  refine ⟨_,_,_,_,_,hp,hl,ha.slice_energy _,Or.inr ⟨ht,?_,by simpa [ht] using hq⟩⟩
  intro ez
  rw [ht,ez,rhs_zero] at hr
  exact zero_ne_one hr

theorem Accept.unit (ha : L.Accept B E) (hb : L.y base = 1) :
    ∃ x z p, L.y = showAt x z p ∧ energy x z = 1 ∧ p.circle := by
  have hn : L.y ≠ 0 := fun e => zero_ne_one ((congrFun e base).symm.trans hb)
  obtain ⟨h,x,z,τ,p,ey,_,he,hp⟩ := ha.factor hn
  rw [ey] at hb
  change h*τ = 1 at hb
  rcases hp with ⟨rfl,hp⟩ | ⟨rfl,_⟩
  · rw [mul_one] at hb
    subst h
    exact ⟨x,z,p,ey,by simpa using he,hp⟩
  · simp at hb

theorem Accept.angular (ha : L.Accept B E) (ey : L.y = showAt x z p) (hp : p.circle)
    (hd : L.d base = 0) :
    ∃ a : ℂ, ∀ b, L.d (none,some b) = a * p.vel b := by
  have e := (ha.slice_clock none).2
  have hz : L.d (none,none) = 0 := hd
  rw [ey,show_p,show_p,hz,zero_mul] at e
  refine ⟨L.d (none,some true)*p false - L.d (none,some false)*p true,?_⟩
  unfold Phase.circle at hp
  rintro (_|_) <;> simp only [Phase.vel_c,Phase.vel_s]
  · linear_combination p false * e - L.d (none,some false) * hp
  · linear_combination p true * e - L.d (none,some true) * hp

def derivative (x : Ax n → ℂ) (z : ℂ) (p : Phase)
    (y : Ax n → ℂ) (w a : ℂ) :=
  panel 0 y w 1 p + panel 1 x z 0 (a • p.vel)

theorem Accept.first (ha : L.Accept B E) (ey : L.y = showAt x z p) (hp : p.circle)
    (hd : L.d base = 0) :
    ∃ y w a, L.d = derivative x z p y w a := by
  obtain ⟨a,he⟩ := ha.angular ey hp hd
  let l := left L.d none
  refine ⟨l ∘ cell,l zcell,a,?_⟩
  have hl : lhs 0 (l ∘ cell) (l zcell) = l := by
    have hl : l none = 0 := hd
    simpa only [hl] using lhs_eq l
  have hr (j) : rhs 0 (a • p.vel) j = L.d (none,j) := by
    cases j with
    | none => exact hd.symm
    | some b => exact (he b).symm
  funext ⟨i,j⟩
  have h := (ha.cross i none j none).2
  have hz : L.d (none,none) = 0 := hd
  rw [ey,hz] at h
  simp only [derivative,panel,square,Pi.add_apply,hl,hr]
  simpa only [l,left,showAt,panel,square,lhs_h,rhs_t,mul_one,one_mul,mul_zero,add_zero]
    using h

end Lens
end SwitchingUES.Waves
