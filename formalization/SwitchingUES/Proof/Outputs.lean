module

public import SwitchingUES.Proof.Skew

/-! All zero-output rows, including d₀ T̂ = (d₀+d₁) T_Y, are internal to one metric group. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Scalar

abbrev DX (J D : Type) := D ⊕ J ⊕ Unit
abbrev DY (J D : Type) := D ⊕ D ⊕ J ⊕ Unit ⊕ Bool ⊕ Unit
abbrev Out (J D : Type) := DX J D ⊕ DY J D

variable (S : Scalar I J D)

def checkX (d : DX J D) (x : Vec (X I J)) : ℝ :=
  Sum.elim (fun c => S.C c (x ∘ Sum.inl))
    (Sum.elim (fun j => x (.inr (.inl j)) -
      (S.P (x ∘ Sum.inl) j + S.E (x ∘ Sum.inl) j))
      (fun _ => x (.inr (.inr ())) - S.Z (x ∘ Sum.inl))) d

def checkY (d : DY J D) (x : Vec (Y I J)) : ℝ :=
  let b := x ∘ Sum.inl
  let c := x ∘ Sum.inr ∘ Sum.inl
  Sum.elim (fun i => S.C i b) (Sum.elim (fun i => S.C i c)
    (Sum.elim (fun j => x (.inr (.inr (.inl j))) - (S.E b j - S.P c j))
      (Sum.elim (fun _ => x (.inr (.inr (.inr (.inl ())))) - (-S.Z c))
        (Sum.elim (fun i => x (.inr (.inr (.inr (.inr i)))) - S.R b i)
          (fun _ => S.d₀ c - (S.d₀ b + S.d₁ b)))))) d

theorem ratX (d : DX J D) : Form (S.checkX d) := by
  rcases d with d|j|⟨⟩
  · exact (S.ratC d).restrict Sum.inl
  · exact (Form.get (I := X I J) (.inr (.inl j))).sub
      (((S.ratP j).add (S.ratE j)).restrict Sum.inl)
  · exact (Form.get (I := X I J) (.inr (.inr ()))).sub (S.ratZ.restrict Sum.inl)

theorem ratY (d : DY J D) : Form (S.checkY d) := by
  let b : I → Y I J := Sum.inl
  let c : I → Y I J := Sum.inr ∘ Sum.inl
  rcases d with d|d|j|⟨⟩|i|⟨⟩
  · exact (S.ratC d).restrict b
  · exact (S.ratC d).restrict c
  · exact (Form.get (I := Y I J) (.inr (.inr (.inl j)))).sub
      (((S.ratE j).restrict b).sub ((S.ratP j).restrict c))
  · exact (Form.get (I := Y I J) (.inr (.inr (.inr (.inl ()))))).sub
      (S.ratZ.restrict c).neg
  · exact (Form.get (I := Y I J) (.inr (.inr (.inr (.inr i))))).sub
      ((S.ratR i).restrict b)
  · exact (S.rat₀.restrict c).sub ((S.rat₀.add S.rat₁).restrict b)

def core : Core (Space I J) (Out J D) where
  free := S.free
  C := Sum.elim (fun d x => S.checkX d (x ∘ Sum.inl)) (fun d x => S.checkY d (x ∘ Sum.inr))
  rational := by
    rintro (d|d)
    · exact (S.ratX d).restrict Sum.inl
    · exact (S.ratY d).restrict Sum.inr
  group := Sum.elim (fun _ => false) (fun _ => true)
  within := by
    rintro (i|i) (d|d) h
    · exact False.elim (h rfl)
    · have e : (pin (Sum.inl i) ∘ (Sum.inr : Y I J → Space I J)) = 0 := by ext; simp [pin]
      exact (congrArg (S.checkY d) e).trans (S.ratY d).at_zero
    · have e : (pin (Sum.inr i) ∘ (Sum.inl : X I J → Space I J)) = 0 := by ext; simp [pin]
      exact (congrArg (S.checkX d) e).trans (S.ratX d).at_zero
    · exact False.elim (h rfl)
  balance := S.balance

structure Rows (x : Vec (Space I J)) : Prop where
  quietX : ∀ d, S.C d (x ∘ tx) = 0
  quietY : ∀ d, S.C d (x ∘ ty) = 0
  quietH : ∀ d, S.C d (x ∘ th) = 0
  eqPX : ∀ j, x (px j) = S.P (x ∘ tx) j + S.E (x ∘ tx) j
  eqZX : x zx = S.Z (x ∘ tx)
  eqPY : ∀ j, x (py j) = S.E (x ∘ ty) j - S.P (x ∘ th) j
  eqZY : x zy = -S.Z (x ∘ th)
  eqR : ∀ b, x (rr b) = S.R (x ∘ ty) b
  readout : S.d₀ (x ∘ th) = S.d₀ (x ∘ ty) + S.d₁ (x ∘ ty)

theorem rows (x : Vec (Space I J)) : (∀ d, S.core.C d x = 0) ↔ S.Rows x := by
  constructor
  · intro h
    have hX (d) := h (Sum.inl d)
    have hY (d) := h (Sum.inr d)
    exact ⟨fun d => hX (.inl d), fun d => hY (.inl d), fun d => hY (.inr (.inl d)),
      fun j => sub_eq_zero.mp (hX (.inr (.inl j))), sub_eq_zero.mp (hX (.inr (.inr ()))),
      fun j => sub_eq_zero.mp (hY (.inr (.inr (.inl j)))),
      sub_eq_zero.mp (hY (.inr (.inr (.inr (.inl ()))))),
      fun b => sub_eq_zero.mp (hY (.inr (.inr (.inr (.inr (.inl b)))))),
      sub_eq_zero.mp (hY (.inr (.inr (.inr (.inr (.inr ()))))))⟩
  · rintro h ((d|j|⟨⟩)|d|d|j|⟨⟩|i|⟨⟩)
    · exact h.quietX d
    · exact sub_eq_zero.mpr (h.eqPX j)
    · exact sub_eq_zero.mpr h.eqZX
    · exact h.quietY d
    · exact h.quietH d
    · exact sub_eq_zero.mpr (h.eqPY j)
    · exact sub_eq_zero.mpr h.eqZY
    · exact sub_eq_zero.mpr (h.eqR i)
    · exact sub_eq_zero.mpr h.readout

end Scalar
end SwitchingUES.Pencils
