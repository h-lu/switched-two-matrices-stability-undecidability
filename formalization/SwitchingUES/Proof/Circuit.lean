module

public import SwitchingUES.Proof.Stamp

/-! Rational formulas with witnesses in unit cubes. The elimination invariant is one rational polynomial test, with all free coordinates specified. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}


/-- Polynomial expressions in the listed coordinates only. -/
inductive Poly {X J : Type} (V : X → J → ℝ) : (X → ℝ) → Prop
| var (j : J) : Poly V (fun x => V x j)
| rat (r : ℚ) : Poly V (fun _ => (r : ℝ))
| add {f g} : Poly V f → Poly V g → Poly V (fun x => f x + g x)
| mul {f g} : Poly V f → Poly V g → Poly V (fun x => f x * g x)

variable {X Y J K : Type} {V : X → J → ℝ} {U : Y → K → ℝ} {f g : X → ℝ}

namespace Poly

theorem subst (h : Poly V f) (p : Y → X) (hp : ∀ i, Poly U (fun y => V (p y) i)) :
    Poly U (fun y => f (p y)) := by
  induction h with
  | var i => exact hp i
  | rat r => exact .rat r
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul _ _ h₁ h₂ => exact .mul h₁ h₂

theorem nat (n : ℕ) : Poly V (fun _ => (n : ℝ)) := by
  simpa using Poly.rat (V := V) n

theorem zero : Poly V (fun _ => 0) := by simpa using Poly.rat (V := V) 0
theorem one : Poly V (fun _ => 1) := by simpa using Poly.rat (V := V) 1

theorem neg (h : Poly V f) : Poly V (fun x => -f x) := by simpa using (Poly.rat (-1)).mul h

theorem sub (h : Poly V f) (k : Poly V g) : Poly V (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem div (h : Poly V f) (r : ℚ) : Poly V (fun x => f x / (r:ℝ)) := by
  simpa only [div_eq_mul_inv, Rat.cast_inv] using h.mul (.rat r⁻¹)

theorem sq (h : Poly V f) : Poly V (fun x => (f x)^2) := by
  simpa only [pow_two] using h.mul h

end Poly

structure Box (A : Type) where
  idx : Type
  fin : Fintype idx
  get : A → idx → I
  onto : Function.Surjective get

attribute [instance] Box.fin

variable {A B : Type}

def single : Box I where
  idx := Unit
  fin := inferInstance
  get := fun a _ => a
  onto := fun f => ⟨f (), by funext i; cases i; rfl⟩

def cube (J : Type) [Fintype J] : Box (J → I) where
  idx := J
  fin := inferInstance
  get := id
  onto := Function.surjective_id

def Box.prod (C : Box A) (D : Box B) : Box (A × B) where
  idx := C.idx ⊕ D.idx
  fin := inferInstance
  get := fun p => Sum.elim (C.get p.1) (D.get p.2)
  onto := by
    intro f
    obtain ⟨a,ha⟩ := C.onto (fun i => f (.inl i))
    obtain ⟨b,hb⟩ := D.onto (fun i => f (.inr i))
    exact ⟨(a,b), by funext i; cases i with
      | inl j => exact congrFun ha j
      | inr j => exact congrFun hb j⟩

def extend (V : X → J → ℝ) (C : Box A) (p : X × A) : J ⊕ C.idx → ℝ :=
  Sum.elim (V p.1) (fun i => (C.get p.2 i).val)

theorem Poly.fst (h : Poly V f) (C : Box A) : Poly (extend V C) (fun p => f p.1) :=
  h.subst Prod.fst (fun i => Poly.var (V := extend V C) (.inl i))

theorem Poly.snd (C : Box A) (i : C.idx) :
    Poly (extend V C) (fun p => (C.get p.2 i).val) := Poly.var (V := extend V C) (.inr i)

def Gate (V : X → J → ℝ) (P : X → Prop) : Prop :=
  ∃ (A : Type) (C : Box A) (f : X × A → ℝ),
    Poly (extend V C) f ∧ ∀ x, P x ↔ ∃ a, f (x,a) = 0

namespace Gate
variable {P Q : X → Prop}

theorem congr (h : Gate V P) (e : ∀ x, P x ↔ Q x) : Gate V Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

theorem subst (h : Gate V P) (p : Y → X) (hp : ∀ i, Poly U (fun y => V (p y) i)) :
    Gate U (fun y => P (p y)) := by
  obtain ⟨A,C,f,hf,h⟩ := h
  refine ⟨A,C,fun z => f (p z.1,z.2),hf.subst (U := extend U C) (fun z : Y × A => (p z.1,z.2)) ?_,fun y => h (p y)⟩
  rintro (i|i)
  · exact (hp i).fst C
  · exact .snd C i

theorem fst (h : Gate V P) (C : Box A) : Gate (extend V C) (fun p => P p.1) :=
  h.subst Prod.fst (fun i => Poly.var (V := extend V C) (.inl i))

theorem eq (hf : Poly V f) (hg : Poly V g) : Gate V (fun x => f x = g x) := by
  refine ⟨I,single,_,(hf.sub hg).fst single,fun x => ?_⟩
  exact ⟨fun h => ⟨bottom,sub_eq_zero.mpr h⟩,fun ⟨_,h⟩ => sub_eq_zero.mp h⟩

theorem bind (C : Box A) {R : X → A → Prop}
    (h : Gate (extend V C) (fun p => R p.1 p.2)) :
    Gate V (fun x => ∃ a, R x a) := by
  obtain ⟨B,D,f,hf,e⟩ := h
  refine ⟨A × B,C.prod D,fun p => f ((p.1,p.2.1),p.2.2),
    hf.subst (U := extend V (C.prod D)) (fun p : X × A × B => ((p.1,p.2.1),p.2.2)) ?_,fun x => ?_⟩
  · rintro ((i|i)|i)
    · exact Poly.var (V := extend V (C.prod D)) (.inl i)
    · exact Poly.var (V := extend V (C.prod D)) (.inr (.inl i))
    · exact Poly.var (V := extend V (C.prod D)) (.inr (.inr i))
  · simp only [Prod.exists]
    exact exists_congr (fun a => e (x,a))

theorem combine (h : Gate V P) (k : Gate V Q)
    (op : Prop → Prop → Prop) (m : ℝ → ℝ → ℝ)
    (hm : ∀ {Z L : Type} {W : Z → L → ℝ} {u v : Z → ℝ},
      Poly W u → Poly W v → Poly W (fun x => m (u x) (v x)))
    (he : ∀ {A B : Type} (_a : A) (_b : B) (f : A → ℝ) (g : B → ℝ),
      op (∃ x, f x = 0) (∃ y, g y = 0) ↔ ∃ p : A × B, m (f p.1) (g p.2) = 0) :
    Gate V (fun x => op (P x) (Q x)) := by
  obtain ⟨A,C,f,hf,e⟩ := h
  obtain ⟨B,D,g,hg,r⟩ := k
  obtain ⟨a,_⟩ := C.onto (fun _ => bottom)
  obtain ⟨b,_⟩ := D.onto (fun _ => bottom)
  refine ⟨A × B,C.prod D,fun p => m (f (p.1,p.2.1)) (g (p.1,p.2.2)), hm ?_ ?_, fun x => ?_⟩
  · exact hf.subst (U := extend V (C.prod D)) (fun p : X × A × B => (p.1,p.2.1)) (by
      rintro (i|i)
      · exact Poly.var (V := extend V (C.prod D)) (.inl i)
      · exact Poly.var (V := extend V (C.prod D)) (.inr (.inl i)))
  · exact hg.subst (U := extend V (C.prod D)) (fun p : X × A × B => (p.1,p.2.2)) (by
      rintro (i|i)
      · exact Poly.var (V := extend V (C.prod D)) (.inl i)
      · exact Poly.var (V := extend V (C.prod D)) (.inr (.inr i)))
  · dsimp only
    rw [e,r]
    exact he a b (fun v => f (x,v)) (fun v => g (x,v))

theorem and (h : Gate V P) (k : Gate V Q) : Gate V (fun x => P x ∧ Q x) := by
  refine h.combine k And (fun x y => x^2 + y^2)
    (fun hx hy => hx.sq.add hy.sq) ?_
  intro A B _ _ f g
  constructor
  · rintro ⟨⟨a,ha⟩,b,hb⟩
    exact ⟨(a,b),by simp [ha,hb]⟩
  · rintro ⟨⟨a,b⟩,h⟩
    change f a ^ 2 + g b ^ 2 = 0 at h
    exact ⟨⟨a,by nlinarith [sq_nonneg (g b)]⟩,b,by nlinarith [sq_nonneg (f a)]⟩

theorem or (h : Gate V P) (k : Gate V Q) : Gate V (fun x => P x ∨ Q x) := by
  refine h.combine k Or (· * ·) (fun hx hy => hx.mul hy) ?_
  intro A B a b f g
  constructor
  · rintro (⟨u,hu⟩ | ⟨v,hv⟩)
    · exact ⟨(u,b),by simp [hu]⟩
    · exact ⟨(a,v),by simp [hv]⟩
  · rintro ⟨⟨u,v⟩,h⟩
    exact (mul_eq_zero.mp h).imp (fun e => ⟨u,e⟩) (fun e => ⟨v,e⟩)

end Gate
end SwitchingUES.Registers
