module

public import SwitchingUES.Proof.Wires
public import SwitchingUES.Proof.Rotation

/-! Lifting polynomials on typed coordinates to all reals, and eliminating finite simultaneous tests. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}


variable {X J : Type} {V : X → J → ℝ}
    {f g : X → ℝ} {P Q : X → Prop}

theorem Poly.lift (hf : Poly V f) :
    ∃ F : (J → ℝ) → ℝ, Poly id F ∧ ∀ x, F (V x) = f x := by
  induction hf with
  | var i => exact ⟨_,.var i,fun _ => rfl⟩
  | rat r => exact ⟨_,.rat r,fun _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_,ha,hf⟩ := ih₁
    obtain ⟨_,hb,hg⟩ := ih₂
    exact ⟨_,ha.add hb,fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨_,ha,hf⟩ := ih₁
    obtain ⟨_,hb,hg⟩ := ih₂
    exact ⟨_,ha.mul hb,fun x => congrArg₂ (· * ·) (hf x) (hg x)⟩

def Algebraic (V : X → J → ℝ) (P : X → Prop) :=
  ∃ f, Poly V f ∧ ∀ x, P x ↔ f x = 0

namespace Algebraic

theorem congr (h : Algebraic V P) (e : ∀ x, P x ↔ Q x) : Algebraic V Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

theorem eq (hf : Poly V f) (hg : Poly V g) : Algebraic V (fun x => f x = g x) :=
  ⟨_,hf.sub hg,fun _ => sub_eq_zero.symm⟩

theorem and (h : Algebraic V P) (k : Algebraic V Q) : Algebraic V (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,r⟩ := k
  refine ⟨_,hf.sq.add hg.sq, fun x => ?_⟩
  dsimp only
  rw [e,r]
  exact ⟨fun ⟨a,b⟩ => by rw [a,b]; norm_num,fun h => ⟨by nlinarith,by nlinarith⟩⟩

theorem all {α : Type} [Fintype α] {R : X → α → Prop}
    (h : ∀ a, Algebraic V (fun x => R x a)) : Algebraic V (fun x => ∀ a, R x a) := by
  classical
  suffices ∀ u : Finset α, Algebraic V (fun x => ∀ a ∈ u, R x a) by simpa using this .univ
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨_,Poly.zero,by simp⟩
  | @insert a u ha ih => exact ((h a).and ih).congr (by simp)

end Algebraic

def both (J : Type) (p : (J → ℝ) × (J → ℝ)) : J ⊕ J → ℝ := Sum.elim p.1 p.2

/-- The single designated coordinate is a real parameter, identical at both ends.
All vertices occurring on an edge have each coordinate bounded by one. -/
structure Equations (J : Type) where
  F : (J → ℝ) → (J → ℝ) → ℝ
  polynomial : Poly (both J) (Function.uncurry F)
  rho : J
  bounds : ∀ {a b}, F a b = 0 → (∀ i, |a i| ≤ 1) ∧ (∀ i, |b i| ≤ 1)
  parameter : ∀ {a b}, F a b = 0 → a rho ∈ I ∧ a rho = b rho
  acyclic : ∀ f : ℕ → J → ℝ, (∀ n, F (f n) (f (n+1)) = 0) → Function.Injective f

def Equations.Path (E : Equations J) (s : ℝ) :=
  ∃ f : ℕ → J → ℝ, (∀ n, E.F (f n) (f (n+1)) = 0) ∧ ∀ n, f n E.rho = s

end SwitchingUES.Registers
