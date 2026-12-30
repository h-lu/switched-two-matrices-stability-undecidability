module

public import SwitchingUES.Proof.GridFlow

/-! A root or first variation of the pulled ideal gives the rational array tests at every nonnegative time. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils Tensors MvPolynomial
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {v : Law} {u : Panel n}

def Setup.ideal (B : Setup n k) (E : EdgeSystem k) (v : Law) :=
  pulled (complexRows (B.rows E)) (Pencil.evolve B.U.grid v)

def signs (i : GridIx n) : ℚ := i.2.elim 1 (fun _ => -1)

theorem signs_sq (i : GridIx n) : complexSigns signs i * complexSigns signs i = 1 := by
  rcases i with ⟨_,_|j⟩ <;> simp [complexSigns,signs]

theorem signs_base : complexSigns signs (base (n := n)) = 1 := by simp [signs,base,complexSigns]

theorem signs_flip (x : Ax n → ℂ) (z : ℂ) (p : Phase) (i : GridIx n) :
    showAt x z (-p) i = complexSigns signs i * showAt x z p i := by
  rcases i with ⟨_,_|j⟩ <;> simp [showAt,signs,panel,square,complexSigns]

namespace Lens

def point (u : Panel n) : Lens n where
  y := u
  δ := fun _ => 0
  diff := ⟨by simp,by simp,by simp⟩

variable (L : Lens n)

def evolve (U : Matrix (GridIx n) (GridIx n) ℝ) : Lens n where
  y := translate U L.y
  δ := L.δ ∘ change U
  diff := by
    constructor
    · intro a; rw [Function.comp_apply,change_C,L.diff.const]
    · intro f g; simp only [Function.comp_apply,map_add,L.diff.add]
    · intro f g; simp only [Function.comp_apply,map_mul,L.diff.mul,eval_change]

theorem evolve_y (U : Matrix (GridIx n) (GridIx n) ℝ) :
    (L.evolve U).y = translate U L.y := rfl

theorem df_sum {I : Type} (s : Finset I) (f : I → RingOf (GridIx n)) :
    L.δ (∑ i ∈ s, f i) = ∑ i ∈ s, L.δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.diff.const 0
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,L.diff.add,ih]

theorem evolve_d (U : Matrix (GridIx n) (GridIx n) ℝ) :
    (L.evolve U).d = translate U L.d := by
  funext i
  change L.δ (change U (X i)) = _
  rw [change_X,L.df_sum]
  simp only [L.diff.mul,L.diff.const,eval_C,mul_zero,add_zero]
  rfl

theorem evolve_one : L.evolve 1 = L := by
  have e : change (1 : Matrix (GridIx n) (GridIx n) ℝ) = AlgHom.id ℂ _ := by
    ext i
    simp [change_X,Matrix.one_apply,apply_ite,ite_mul]
  have he {M N : Lens n} (a : M.y = N.y) (b : M.δ = N.δ) : M = N := by
    cases M; cases N; congr
  exact he (translate_start _) (show L.δ ∘ change 1 = L.δ by rw [e]; rfl)

structure Travels (B : Setup n k) (E : EdgeSystem k) (v : Law) : Prop where
  root : Root (B.ideal E v) L.y
  kill : ∀ f ∈ B.ideal E v, L.δ f = 0

variable {L}

theorem root_travels (h : Root (B.ideal E v) u) : (point u).Travels B E v :=
  ⟨h,fun _ _ => rfl⟩

theorem Travels.tests (h : L.Travels B E v) {t : ℝ} (ht : 0 ≤ t) :
    (L.evolve (Pencil.evolve B.U.grid v t)).Accept B E := by
  intro f hf
  have he : change (Pencil.evolve B.U.grid v t) (ofRat f) ∈ B.ideal E v :=
    Ideal.subset_span ⟨t,ht,ofRat f,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨(eval_change _ _ _).symm.trans (h.root _ he),h.kill _ he⟩

theorem Travels.start (h : L.Travels B E v) (hv : Control v) : L.Accept B E := by
  have u := h.tests (le_refl (0 : ℝ))
  rwa [B.U.grid_aff.start hv,L.evolve_one] at u

end Lens
end SwitchingUES.Waves
