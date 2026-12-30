module

public import SwitchingSupplement.Proof.Body

/-! Damping planes with a common damped coordinate and a single auxiliary undamped coordinate. Each plane has a freely chosen rational endpoint rotation. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


open Pencils Dynamics
open scoped Classical
variable {I O : Type} [Fintype I] [Fintype O]

abbrev Z (O : Type) := Unit ⊕ Unit ⊕ O
abbrev Full (I O : Type) := I ⊕ Unit ⊕ Unit ⊕ Z O × Bool
def blank : Z O := .inl ()
def anchor : Z O := .inr (.inl ())
def site (o : O) : Z O := .inr (.inr o)
def orig (i : I) : Full I O := .inl i
def aux : Full I O := .inr (.inl ())
def hub : Full I O := .inr (.inr (.inl ()))
def plane (j : Z O) (b : Bool) : Full I O := .inr (.inr (.inr (j,b)))
def f (j : Z O) : Full I O := plane j false
def g (j : Z O) : Full I O := plane j true

def σ (O : Type) [Fintype O] : ℚ := (Fintype.card (Z O) : ℚ)⁻¹

theorem pos (O : Type) [Fintype O] : 0 < (σ O:ℝ) := by
  have h : 0 < Fintype.card (Z O) := Fintype.card_pos_iff.mpr ⟨blank⟩
  simp only [σ,Rat.cast_inv,Rat.cast_natCast]
  positivity

theorem small (O : Type) [Fintype O] : (σ O:ℝ) ≤ 1 := by
  have h : 0 < Fintype.card (Z O) := Fintype.card_pos_iff.mpr ⟨blank⟩
  rw [σ,Rat.cast_inv,Rat.cast_natCast,inv_le_one₀ (by positivity)]
  exact_mod_cast h

def row (S : Body I O) (v : ℝ) (j : Z O) (x : Vec (Full I O)) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => x aux) (fun o => S.C v o (x ∘ orig))) j

def pull (S : Body I O) (v : ℝ) (x : Vec (Full I O)) (i : I) :=
  ∑ o, S.C v o (pin i) * x (g (site o))

def rotor (S : Body I O) (ω : Z O → ℚ) (v : ℝ) (x : Vec (Full I O)) (j : Z O) (b : Bool) :=
  if b then row S v j x - x (g j) - (2*v*ω j)*x (f j)
  else (σ O:ℝ)*x hub - x (f j) + (2*v*ω j)*x (g j)

def damped (S : Body I O) (ω : Z O → ℚ) (v : ℝ) (x : Vec (Full I O)) : Vec (Full I O) :=
  Sum.elim (fun i => S.K v (x ∘ orig) i - pull S v x i)
    (Sum.elim (fun _ => -x (g anchor))
      (Sum.elim (fun _ => -(x hub) - (σ O:ℝ)*∑ j, x (f j))
        (fun e => rotor S ω v x e.1 e.2)))

def mass (u : Vec O) : Vec (Z O) :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) u)

def weight (w : Vec I) (u : Vec O) : Vec (Full I O) :=
  Sum.elim w (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun e => mass u e.1)))

def loss (u : Vec O) (x : Vec (Full I O)) :=
  x hub ^ 2 + ∑ j, (mass u j * ((x (f j))^2 + (x (g j))^2) +
    (σ O:ℝ) * (1 - mass u j) * x (f j) * x hub)

def embed (x : Vec I) : Vec (Full I O) :=
  Sum.elim x (fun _ => 0)

def off (x : Vec (Full I O)) :=
  x hub = 0 ∧ (∀ j, x (f j) = 0) ∧ (∀ j, x (g j) = 0)

omit [Fintype I] [Fintype O] in
theorem off_embed (x : Vec I) : off (embed x : Vec (Full I O)) := ⟨rfl,fun _ => rfl,fun _ => rfl⟩

omit [Fintype I] [Fintype O] in
theorem off.recover {x : Vec (Full I O)} (h : off x) (a : x aux = 0) :
    x = embed (x ∘ orig) := by
  ext i
  rcases i with i|⟨⟩|⟨⟩|⟨j,_|_⟩
  · rfl
  · exact a
  · exact h.1
  · exact h.2.1 j
  exact h.2.2 j


variable {S : Body I O} {ω : Z O → ℚ} {w : Vec I} {u : Vec O}

omit [Fintype I] [Fintype O] in
theorem mass_range (a : ∀ j, u j ∈ Icc (1/2:ℝ) 1) : ∀ j, mass u j ∈ Icc (1/2:ℝ) 1 := by
  rintro (_|_|o)
  · change (1:ℝ) ∈ Icc _ _; norm_num
  · change (1:ℝ) ∈ Icc _ _; norm_num
  exact a o

omit [Fintype O] in
theorem weight_range (a : S.Balanced w u) : ∀ i, weight w u i ∈ Icc (1/2:ℝ) 1 := by
  rintro (i|_|_|⟨j,_⟩)
  · exact a.weight i
  · change (1:ℝ) ∈ Icc _ _; norm_num
  · change (1:ℝ) ∈ Icc _ _; norm_num
  exact mass_range a.row j

omit [Fintype I] in
theorem off.pull {x : Vec (Full I O)} (h : off x) (v : ℝ) (i : I) : pull S v x i = 0 :=
  Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (h.2.2 (site j))

omit [Fintype I] in
theorem off.damped_orig {x : Vec (Full I O)} (h : off x) (v : ℝ) :
    damped S ω v x ∘ orig = S.K v (x ∘ orig) := by
  ext i
  exact sub_eq_self.mpr (h.pull v i)

omit [Fintype I] in
theorem off.damped_g {x : Vec (Full I O)} (h : off x) (v : ℝ) (j : Z O) :
    damped S ω v x (g j) = row S v j x := by
  change row S v j x - x (g j) - (2*v*ω j)*x (f j) = _
  rw [h.2.1,h.2.2,mul_zero,sub_zero,sub_zero]

omit [Fintype I] in
theorem embed_action {x : Vec I} {v : ℝ} (a : ∀ o, S.C v o x = 0) :
    damped S ω v (embed x) = embed (S.K v x) := by
  have h := off_embed (O := O) x
  ext i
  rcases i with i|⟨⟩|⟨⟩|⟨j,_|_⟩
  · exact congrFun (h.damped_orig (S := S) (ω := ω) v) i
  · exact neg_zero
  · change -(0:ℝ) - (σ O:ℝ)*∑ j, embed x (f j) = 0
    simp [h.2.1]
  · change (σ O:ℝ)*0 - 0 + (2*v*ω j)*0 = 0; ring
  change damped _ _ _ _ (g j) = 0
  rw [h.damped_g]
  rcases j with _|_|o
  · rfl
  · rfl
  exact a o

-- Share the generated equations across downstream imports.
attribute [local simp] plane.eq_1 orig.eq_1 g.eq_1 damped.eq_1 rotor.eq_1

end SwitchingUES.Supplement.Tag
