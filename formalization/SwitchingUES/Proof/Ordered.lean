module

public import SwitchingUES.Proof.TestSpan
public import SwitchingUES.Proof.PolynomialGraph

/-! The directed edge is coded twice. A reversal of the clock negates the orientation and exchanges the endpoint groups. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Registers Tensors MvPolynomial

abbrev EdgeSystem (k : ℕ) := Equations (Fin k)
abbrev Data (k : ℕ) := Slot k → ℝ
abbrev Node (k : ℕ) := Fin k → ℝ

variable {k : ℕ}

def group (a : Data k) (b : Bool) : Node k := fun i => a (some (b,i))

def Valid (E : EdgeSystem k) (a : Data k) :=
  (a none = 1 ∧ E.F (group a false) (group a true) = 0) ∨
  (a none = -1 ∧ E.F (group a true) (group a false) = 0)

def exchange (a : Data k) : Data k :=
  fun i => i.elim (-a none) (fun e => a (some (!e.1,e.2)))

def pack (x y : Node k) : Data k :=
  fun i => i.elim 1 (fun e => if e.1 then y e.2 else x e.2)

@[simp] theorem exchange_none (a : Data k) : exchange a none = -a none := rfl
@[simp] theorem exchange_group (a : Data k) (b : Bool) :
    group (exchange a) b = group a (!b) := rfl

@[simp] theorem exchange_twice (a : Data k) : exchange (exchange a) = a := by
  funext i
  rcases i with _|⟨b,j⟩ <;> simp [exchange]

@[simp] theorem pack_sign (x y : Node k) : pack x y none = 1 := rfl
@[simp] theorem pack_f (x y : Node k) : group (pack x y) false = x := rfl
@[simp] theorem pack_t (x y : Node k) : group (pack x y) true = y := rfl

variable {E : EdgeSystem k} {a : Data k}
theorem Valid.turn (h : Valid E a) : Valid E (exchange a) := by
  unfold Valid at *
  simp only [exchange_none,exchange_group,Bool.not_false,Bool.not_true,neg_inj]
  exact h.elim (fun e => Or.inr e) (fun e => Or.inl ⟨by rw [e.1,neg_neg],e.2⟩)

theorem Valid.bound (h : Valid E a) (i : Slot k) : |a i| ≤ 1 := by
  rcases i with _|⟨b,j⟩
  · rcases h with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e]
  · rcases h with ⟨_,e⟩ | ⟨_,e⟩
    · cases b
      · exact (E.bounds e).1 j
      · exact (E.bounds e).2 j
    · cases b
      · exact (E.bounds e).2 j
      · exact (E.bounds e).1 j

theorem Valid.sign (h : Valid E a) : a none = 1 ∨ a none = -1 :=
  h.imp And.left And.left

theorem Valid.pos (h : Valid E a) (e : a none = 1) : E.F (group a false) (group a true) = 0 :=
  h.elim And.right fun u => False.elim (by linarith [u.1])

theorem Valid.coord (h : Valid E a) : group a false E.rho = group a true E.rho :=
  h.elim (fun u => (E.parameter u.2).2) fun u => (E.parameter u.2).2.symm

theorem algebraic_valid (E : EdgeSystem k) : Algebraic id (Valid E) := by
  have he (b : Bool) : Algebraic (id : Data k → Data k)
      (fun a => E.F (group a b) (group a (!b)) = 0) := by
    apply Algebraic.eq _ Poly.zero
    exact E.polynomial.subst (fun a => (group a b, group a (!b))) (by
      rintro (j|j) <;> exact .var _)
  obtain ⟨f,hf,ef⟩ := (Algebraic.eq (Poly.var none) Poly.one).and (he false)
  obtain ⟨g,hg,eg⟩ := (Algebraic.eq (Poly.var none) Poly.one.neg).and (he true)
  exact ⟨_,hf.mul hg,fun a => by rw [mul_eq_zero,← ef,← eg]; rfl⟩

theorem extend_poly {J : Type} {f : (J → ℝ) → ℝ} (h : Poly id f) :
    ∃ p : QPoly J, ∀ x, aeval (cx x) p = (f x : ℂ) := by
  induction h with
  | var j => exact ⟨X j,by simp [cx]⟩
  | rat r => exact ⟨C r,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p*q,by simp [hp,hq]⟩

theorem valid_test (E : EdgeSystem k) :
    ∃ p : QPoly (Slot k), ∀ x, Valid E x ↔ aeval (cx x) p = 0 := by
  obtain ⟨f,hf,e⟩ := algebraic_valid E
  obtain ⟨p,hp⟩ := extend_poly hf
  exact ⟨p,fun x => by rw [hp,e,Complex.ofReal_eq_zero]⟩

end SwitchingUES.Waves
