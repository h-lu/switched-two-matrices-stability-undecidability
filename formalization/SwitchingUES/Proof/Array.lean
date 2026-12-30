module

public import SwitchingUES.Proof.Ordered

/-! The measured array and rational tests. Samples allow arbitrary complex scaling, with real directed data on the normalized factors. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Tensors MvPolynomial
variable {n k : ℕ}

abbrev LeftIx (n : ℕ) := Option (Option (Ax n))
abbrev RightIx := Option Bool
abbrev GridIx (n : ℕ) := LeftIx n × RightIx
abbrev Panel (n : ℕ) := GridIx n → ℂ

def base : GridIx n := (none, none)
def cell (i : Ax n) : LeftIx n := some (some i)
def zcell : LeftIx n := some none

def lhs (h : ℂ) (x : Ax n → ℂ) (z : ℂ) : LeftIx n → ℂ :=
  fun i => i.elim h (fun j => j.elim z x)
def rhs (τ : ℂ) (p : Phase) : RightIx → ℂ := fun j => j.elim τ p
def square (l : LeftIx n → ℂ) (r : RightIx → ℂ) : Panel n := fun i => l i.1 * r i.2
def panel (h : ℂ) (x : Ax n → ℂ) (z τ : ℂ) (p : Phase) := square (lhs h x z) (rhs τ p)
def showAt (x : Ax n → ℂ) (z : ℂ) (p : Phase) := panel 1 x z 1 p

def strip {α : Type} (l : Option α → ℂ) (i : α) := l (some i)

theorem lhs_eq (l : LeftIx n → ℂ) : lhs (l none) (l ∘ cell) (l zcell) = l := by
  funext i; rcases i with _|(_|i) <;> rfl

theorem rhs_eq (r : RightIx → ℂ) : rhs (r none) (strip r) = r := by
  funext i; cases i <;> rfl

theorem lhs_zero : lhs (n := n) 0 0 0 = 0 := by funext i; rcases i with _|(_|i) <;> rfl
theorem rhs_zero : rhs 0 0 = 0 := by funext i; cases i <;> rfl

@[simp] theorem lhs_h (h x z) : lhs (n := n) h x z none = h := rfl
@[simp] theorem lhs_z (h x z) : lhs (n := n) h x z zcell = z := rfl
@[simp] theorem lhs_x (h x z) (i : Ax n) : lhs h x z (cell i) = x i := rfl
@[simp] theorem rhs_t (τ p) : rhs τ p none = τ := rfl
@[simp] theorem rhs_p (τ p b) : rhs τ p (some b) = p b := rfl
@[simp] theorem show_base (x : Ax n → ℂ) (z p) : showAt x z p base = 1 := one_mul _
@[simp] theorem show_x (x : Ax n → ℂ) (z p i) : showAt x z p (cell i,none) = x i := mul_one _
@[simp] theorem show_z (x : Ax n → ℂ) (z p) : showAt x z p (zcell,none) = z := mul_one _
@[simp] theorem show_p (x : Ax n → ℂ) (z p b) : showAt x z p (none,some b) = p b := one_mul _

def Setup.samples (B : Setup n k) (E : EdgeSystem k) : Set (Panel n) :=
  {u | ∃ (c : ℂ) (p : Phase) (x : Ax n → ℂ) (z : ℂ) (a : Data k),
    p.circle ∧ energy x z = 1 ∧ Valid E a ∧ x = B.position p (cx a) ∧
    u = c • showAt x z p}

def Setup.rows (B : Setup n k) (E : EdgeSystem k) : Set (QPoly (GridIx n)) :=
  {F | ∀ u ∈ B.samples E, eval u (ofRat F) = 0}

structure Lens (n : ℕ) where
  y : Panel n
  δ : RingOf (GridIx n) → ℂ
  diff : Tangent y δ

namespace Lens
variable (L : Lens n) {B : Setup n k} {E : EdgeSystem k}

def D : Probe (Panel n) (GridIx n) := ⟨id,L.y,L.δ,L.diff⟩
def d (i) := L.δ (X i)
def Accept (B : Setup n k) (E : EdgeSystem k) := L.D.Tests (B.samples E)

theorem var (i) : L.D.Germ (fun u => u i) (L.d i) := L.D.coord i

theorem var' (i) : L.D.Has (fun u => u i) := (L.var i).has

variable {L}
theorem Accept.cross (h : L.Accept B E) (i l : LeftIx n) (j r : RightIx) :
    L.y (i,j)*L.y (l,r) = L.y (i,r)*L.y (l,j) ∧
    L.d (i,j)*L.y (l,r) + L.y (i,j)*L.d (l,r) =
      L.d (i,r)*L.y (l,j) + L.y (i,r)*L.d (l,j) := by
  have e := Probe.Tests.germ h (((L.var (i,j)).mul (L.var (l,r))).sub
    ((L.var (i,r)).mul (L.var (l,j)))) (by
      rintro _ ⟨c,p,x,z,a,_,_,_,_,rfl⟩
      simp only [Pi.smul_apply,smul_eq_mul,showAt,panel,square]; ring)
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2⟩

def left (u : Panel n) (j : RightIx) (i : LeftIx n) := u (i,j)
theorem Accept.slice_clock (h : L.Accept B E) (i : LeftIx n) :
    L.y (i,some false)^2 + L.y (i,some true)^2 = L.y (i,none)^2 ∧
    L.d (i,some false)*L.y (i,some false) + L.d (i,some true)*L.y (i,some true) =
      L.d (i,none)*L.y (i,none) := by
  have r (j) := (L.var (i,j)).mul (L.var (i,j))
  have e := Probe.Tests.germ h (((r (some false)).add (r (some true))).sub (r none)) (by
    rintro _ ⟨c,p,x,z,a,hp,_,_,_,rfl⟩
    simp only [Pi.smul_apply,smul_eq_mul,showAt,panel,square,rhs_t,rhs_p]
    unfold Phase.circle at hp
    linear_combination (c * lhs 1 x z i)^2 * hp)
  change (L.y _ * L.y _ + L.y _ * L.y _ - L.y _ * L.y _ = 0) ∧
    (L.d _ * L.y _ + L.y _ * L.d _ + (L.d _ * L.y _ + L.y _ * L.d _) -
      (L.d _ * L.y _ + L.y _ * L.d _) = 0) at e
  exact ⟨by linear_combination e.1,by linear_combination e.2 / 2⟩

theorem Accept.slice_energy (h : L.Accept B E) (j : RightIx) :
    energy (fun i => L.y (cell i,j)) (L.y (zcell,j)) = L.y (none,j)^2 := by
  have s (i) := (L.var (i,j)).mul (L.var (i,j))
  have f := Probe.Germ.sum (D := L.D) (F := fun i u => u (cell i,j)*u (cell i,j))
    (d := fun i => L.d (cell i,j)*L.y (cell i,j) + L.y (cell i,j)*L.d (cell i,j))
    Finset.univ (fun i _ => s (cell i))
  have e := Probe.Tests.germ h ((f.add (s zcell)).sub (s none)) (by
    rintro _ ⟨c,p,x,z,a,_,he,_,_,rfl⟩
    simp only [Pi.smul_apply,smul_eq_mul,showAt,panel,square,lhs_h,lhs_z,lhs_x]
    have u : ∀ i, c * (x i * rhs 1 p j) * (c * (x i * rhs 1 p j)) =
        (c*rhs 1 p j)^2 * (x i * x i) := fun _ => by ring
    simp only [u,← Finset.mul_sum]
    unfold energy dot at he
    linear_combination (c*rhs 1 p j)^2 * he)
  rw [sq]; exact sub_eq_zero.mp e.1

end Lens
end SwitchingUES.Waves
