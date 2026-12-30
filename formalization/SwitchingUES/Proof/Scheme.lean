module

public import SwitchingUES.Proof.Forms

/-! Reindex a sparse coupling to the precise rational Line of the reviewed statement. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

open scoped Classical

def pin (j : I) : Vec I := fun i => if i = j then 1 else 0

theorem Form.pin_coeff {f : Vec I → ℝ} (h : Form f) (j : I) :
    f (pin j) = (h.choose j : ℝ) := by
  rw [h.choose_spec]
  simp [pin,mul_ite]

theorem Form.on_basis {f : Vec I → ℝ} (h : Form f) (x : Vec I) :
    f x = ∑ j, f (pin j) * x j := by
  rw [h.choose_spec x]
  exact Finset.sum_congr rfl fun i _ => by rw [h.pin_coeff]

theorem Aff.on_basis {f : ℝ → Vec I → ℝ} (h : Aff f) (v : ℝ) (x : Vec I) :
    f v x = ∑ j, f v (pin j) * x j := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  simp only [h,add_mul,mul_assoc, Finset.sum_add_distrib,← Finset.mul_sum]
  rw [ha.on_basis x,hb.on_basis x]

structure Site (I : Type) where
  Y : I → Bool
  row : I
  col : I
  rowY : Y row = true
  colX : Y col = false

omit [Fintype I] in
theorem Site.different (S : Site I) : S.row ≠ S.col :=
  fun he => (show true ≠ false by decide) (S.rowY.symm.trans ((congrArg S.Y he).trans S.colX))

def wt (y : Bool) (s : ℝ) := if y then (1+s)⁻¹ else 1

structure Scheme (I : Type) [Fintype I] extends Site I where
  A : FieldOp I
  aff : Pencil A
  vacancy : ∀ v, A v (pin col) row = 0

namespace Scheme

variable (S : Scheme I)

def act (s v : ℝ) (x : Vec I) (i : I) :=
  S.A v x i - (if i = S.row then (1+s) * v * x S.col else 0)

abbrev num (I : Type) [Fintype I] := Fintype.equivFin I

def raw (v : ℚ) (i j : I) : ℚ := ((S.aff i).at_rat v).choose j

def table (v : ℚ) : Mat (Fintype.card I) ℚ :=
  Matrix.of fun i j => S.raw v ((num I).symm i) ((num I).symm j)

theorem entry (v : ℚ) (i j : I) :
    (S.table v (num I i) (num I j) : ℝ) = S.A v (pin j) i := by
  unfold table
  rw [Matrix.of_apply]
  simp only [Equiv.symm_apply_apply]
  exact (((S.aff i).at_rat v).pin_coeff j).symm

abbrev line : Line where
  order := Fintype.card I
  positive := Fintype.card_pos_iff.mpr ⟨S.row⟩
  first := S.table 0
  template := S.table (1/2)
  row := num I S.row
  col := num I S.col
  offDiag := fun h => S.different ((num I).injective h)
  Y := Finset.univ.filter fun i => S.Y ((num I).symm i)
  rowY := by simp [S.rowY]
  colX := by simp [S.colX]

theorem weight (s : ℝ) (i : I) :
    S.line.weight s (num I i) = wt (S.Y i) s := by simp [Line.weight,line,wt]

def blend (s v : ℝ) : Mat (Fintype.card I) ℝ :=
  (1-2*v) • S.line.pair s 0 + (2*v) • S.line.pair s 1

theorem entry0 (s : ℝ) (i j : I) :
    S.line.pair s 0 (num I i) (num I j) = S.A 0 (pin j) i := by
  simpa [line,Line.pair] using S.entry 0 i j

theorem entry1 (s : ℝ) (i j : I) :
    S.line.pair s 1 (num I i) (num I j) =
    S.A (1/2) (pin j) i - (if i = S.row ∧ j = S.col then (1+s)/2 else 0) := by
  simp only [line,Line.pair,one_ne_zero,ite_false,Matrix.of_apply,Equiv.apply_eq_iff_eq]
  split
  · next h => rw [h.1,h.2,S.vacancy]; ring
  · simpa using S.entry (1/2) i j

theorem entry_blend (s v : ℝ) (i j : I) :
    S.blend s v (num I i) (num I j) =
    S.A v (pin j) i - (if i = S.row ∧ j = S.col then (1+s)*v else 0) := by
  simp only [blend, Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,S.entry0,S.entry1]
  have hi : S.A v (pin j) i = (1-2*v) * S.A 0 (pin j) i + (2*v) * S.A (1/2) (pin j) i :=
    (S.aff i).interp _ _
  rw [hi]
  split <;> ring

theorem action (s v : ℝ) (x : State (Fintype.card I)) (i : I) :
    (S.blend s v).mulVec x (num I i) = S.act s v (x ∘ num I) i := by
  change (∑ j, S.blend s v (num I i) j * x j) = _
  rw [← (num I).sum_comp]
  simp only [S.entry_blend,sub_mul,Finset.sum_sub_distrib,act,Function.comp_apply]
  have h : S.A v (x ∘ num I) i = ∑ j, S.A v (pin j) i * x (num I j) :=
    (S.aff i).on_basis _ _
  rw [h]
  by_cases he : i = S.row <;> simp [he,ite_mul]

end Scheme
end SwitchingUES.Pencils
