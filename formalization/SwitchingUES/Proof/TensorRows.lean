module

public import SwitchingUES.Proof.Coordinates

/-! Finitely many rational rows impose symmetry, the half-turn involution and all ideal tests. This uses only finite-dimensional rational linear algebra. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils
open scoped Classical

variable [Fintype I]

structure Tests (I : Type) [Fintype I] where
  D : Type
  fin : Fintype D
  C : D → Vec I → ℝ
  rat : ∀ d, Form (C d)

attribute [instance] Tests.fin

theorem finite_rows (P : Vec I → Prop)
    (sep : ∀ x, (∀ f, Form f → (∀ y, P y → f y = 0) → f x = 0) → P x) :
    ∃ T : Tests I, ∀ x, (∀ d, T.C d x = 0) ↔ P x := by
  let F (a : I → ℚ) (x : Vec I) := ∑ i, (a i : ℝ) * x i
  let A := {a | ∀ y, P y → F a y = 0}
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℚ) A).mp
    (IsNoetherian.noetherian _)
  let T : Tests I := ⟨↥s, inferInstance,fun a => F a.val,fun a => ⟨_,fun _ => rfl⟩⟩
  refine ⟨T,fun x => ⟨fun h => sep x ?_,fun hp d => hs d.property x hp⟩⟩
  rintro f ⟨a,ha⟩ hf
  have ha' : a ∈ A := fun y hy => (ha y).symm.trans (hf y hy)
  have hu : a ∈ Submodule.span ℚ (s : Set (I → ℚ)) := he ▸ Submodule.subset_span ha'
  rw [ha]
  change F a x = 0
  clear ha ha' hf f
  induction hu using Submodule.span_induction with
  | mem y hy => exact h ⟨y,hy⟩
  | zero => simp [F]
  | add a b _ _ ha hb => simpa [F,add_mul,Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb
  | smul r a _ ha => simpa [F,Finset.mul_sum,mul_assoc] using congrArg ((r : ℝ) * ·) ha

abbrev QPoly (I : Type) := MvPolynomial I ℚ

def flipSign (σ : I → ℚ) (w : Tuple n I) : ℚ := ∏ i, σ (w i)

def Constraints (G : Set (QPoly I)) (σ : I → ℚ) (T : Tensor n I) :=
  Symm T ∧ (∀ w, (flipSign σ w : ℝ) * T w = T w) ∧
    ∀ p ∈ G, ∀ q, row n (q*p) T = 0

theorem tests (G : Set (QPoly I)) (σ : I → ℚ) (n : ℕ) :
    ∃ C : Tests (Tuple n I), ∀ x, (∀ d, C.C d x = 0) ↔ Constraints G σ x := by
  apply finite_rows
  intro x h
  refine ⟨fun w u he => sub_eq_zero.mp ?_,fun w => sub_eq_zero.mp ?_,
    fun p hp q => h _ (row_form _ _) (fun _ hy => hy.2.2 p hp q)⟩
  · exact h _ ((Form.get w).sub (.get u)) (fun _ hy => sub_eq_zero.mpr (hy.1 w u he))
  · exact h _ ((Form.mul (flipSign σ w) (.get w)).sub (.get w)) (fun _ hy =>
      sub_eq_zero.mpr (hy.2.1 w))

def complexSigns (σ : I → ℚ) : I → ℂ := fun i => σ i

def complexRows (G : Set (QPoly I)) : Set (RingOf I) := ofRat '' G

variable {G : Set (QPoly I)} {σ : I → ℚ} {T : Tensor n I}

theorem Constraints.even (hc : Constraints G σ T) : Even (complexSigns σ) (moment T) := by
  intro m w
  by_cases e : m = n
  · subst m
    rw [hc.1.read]
    simpa [parity,complexSigns,flipSign] using congrArg Complex.ofReal (hc.2.1 w)
  · rw [moment_grade _ e w,mul_zero]

theorem Constraints.kills (hc : Constraints G σ T) :
    Kills (Ideal.span (complexRows G)) (moment T) := by
  apply Kills.of_generators
  rintro _ ⟨p,hp,rfl⟩ q
  induction q using word_induct with
  | hw m w =>
    let r : QPoly I := ∏ j, X (w j)
    have e : ofRat r = word w := by simp [r,ofRat,word]
    rw [← e,← map_mul,← row_eq,hc.2.2 p hp r,Complex.ofReal_zero]
  | hs c q hq => rw [smul_mul_assoc,map_smul,hq,smul_zero]
  | ha q r hq hr => rw [add_mul,map_add,hq,hr,add_zero]

end SwitchingUES.Tensors
