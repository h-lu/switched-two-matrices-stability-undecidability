module

public import SwitchingSupplement.Proof.Body

/-! An X block and one Y block per parameter, with just one common input column. Adapted from the checked scalar Coupling and Outputs modules. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

abbrev X := Scalar.X
abbrev Y := Scalar.Y
abbrev DX := Scalar.DX
abbrev DY := Scalar.DY
abbrev Space (p : ℕ) (I J : Type) := X I J ⊕ Fin p × Y I J
abbrev Out (p : ℕ) (J O : Type) := DX J O ⊕ Fin p × DY J O

def tx (i : I) : Space p I J := .inl (.inl i)
def px (j : J) : Space p I J := .inl (.inr (.inl j))
def zx : Space p I J := .inl (.inr (.inr ()))
def block (l : Fin p) (a : Y I J) : Space p I J := .inr (l,a)
def ty (l : Fin p) (i : I) : Space p I J := block l (.inl i)
def th (l : Fin p) (i : I) : Space p I J := block l (.inr (.inl i))
def py (l : Fin p) (j : J) : Space p I J := block l (.inr (.inr (.inl j)))
def zy (l : Fin p) : Space p I J := block l (.inr (.inr (.inr (.inl ()))))
def rr (l : Fin p) (b : Bool) : Space p I J := block l (.inr (.inr (.inr (.inr b))))

def κ (ξ : ℚ) (s : Point p) (i : Fin p) := 1 + (ξ:ℝ) * s i

variable (S : Detector p I J O)

def move (ξ : ℚ) (s : Point p) (v : ℝ) (x : Vec (Space p I J)) : Vec (Space p I J) :=
  Sum.elim
    (Sum.elim (S.K v (x ∘ tx)) (Sum.elim
      (S.U.drive v (x ∘ px) (x zx))
      (fun _ => -(v * S.U.obs (x ∘ px)) + v * ∑ l, x (rr l false))))
    (fun e => let l := e.1
      Sum.elim (S.K v (x ∘ ty l)) (Sum.elim (S.K v (x ∘ th l))
        (Sum.elim (S.U.drive v (x ∘ py l) (x (zy l))) (Sum.elim
          (fun _ => -(v * S.U.obs (x ∘ py l)) + v * x (rr l false))
          (fun b => spin (S.freq l) (x ∘ rr l) b -
            if b then 0 else v * x (zy l) + κ ξ s l * v * x zx)))) e.2)

def checkX (d : DX J O) (x : Vec (X I J)) : ℝ :=
  Sum.elim (fun c => S.C c (x ∘ Sum.inl))
    (Sum.elim (fun j => x (.inr (.inl j)) -
      (S.P (x ∘ Sum.inl) j + ∑ i, S.E i (x ∘ Sum.inl) j))
      (fun _ => x (.inr (.inr ())) - S.Z (x ∘ Sum.inl))) d

def checkY (ξ : ℚ) (l : Fin p) (d : DY J O) (x : Vec (Y I J)) : ℝ :=
  let b := x ∘ Sum.inl
  let c := x ∘ Sum.inr ∘ Sum.inl
  Sum.elim (fun i => S.C i b) (Sum.elim (fun i => S.C i c)
    (Sum.elim (fun j => x (.inr (.inr (.inl j))) - (S.E l b j - S.P c j))
      (Sum.elim (fun _ => x (.inr (.inr (.inr (.inl ())))) - (-S.Z c))
        (Sum.elim (fun i => x (.inr (.inr (.inr (.inr i)))) - S.R l b i)
          (fun _ => S.d₀ c - (S.d₀ b + (ξ:ℝ) * S.d l b)))))) d

def check (ξ : ℚ) (d : Out p J O) (x : Vec (Space p I J)) :=
  Sum.elim (fun a => checkX S a (x ∘ Sum.inl))
    (fun e => checkY S ξ e.1 e.2 (x ∘ block e.1)) d

theorem ratX (d : DX J O) : Form (checkX S d) := by
  rcases d with d|j|⟨⟩
  · exact (S.ratC d).restrict Sum.inl
  · exact (Form.get (I := X I J) (.inr (.inl j))).sub
      (((S.ratP j).add (Form.sum _ (u := fun i w => S.E i w j)
        (fun i _ => S.ratE i j))).restrict Sum.inl)
  exact (Form.get (I := X I J) (.inr (.inr ()))).sub (S.ratZ.restrict Sum.inl)

theorem ratY (ξ : ℚ) (l : Fin p) (d : DY J O) : Form (checkY S ξ l d) := by
  let b : I → Y I J := Sum.inl
  let c : I → Y I J := Sum.inr ∘ Sum.inl
  rcases d with d|d|j|⟨⟩|i|⟨⟩
  · exact (S.ratC d).restrict b
  · exact (S.ratC d).restrict c
  · exact (Form.get (I := Y I J) (.inr (.inr (.inl j)))).sub
      (((S.ratE l j).restrict b).sub ((S.ratP j).restrict c))
  · exact (Form.get (I := Y I J) (.inr (.inr (.inr (.inl ()))))).sub (S.ratZ.restrict c).neg
  · exact (Form.get (I := Y I J) (.inr (.inr (.inr (.inr i))))).sub ((S.ratR l i).restrict b)
  exact (S.rat₀.restrict c).sub ((S.rat₀.add (Form.mul ξ (S.ratD l))).restrict b)

theorem rational (ξ : ℚ) (d : Out p J O) : Form (check S ξ d) := by
  rcases d with d|⟨l,d⟩
  · exact (ratX S d).restrict Sum.inl
  exact (ratY S ξ l d).restrict (block l)

structure Rows (ξ : ℚ) (x : Vec (Space p I J)) : Prop where
  quietX : ∀ d, S.C d (x ∘ tx) = 0
  quietY : ∀ l d, S.C d (x ∘ ty l) = 0
  quietH : ∀ l d, S.C d (x ∘ th l) = 0
  eqPX : ∀ j, x (px j) = S.P (x ∘ tx) j + ∑ l, S.E l (x ∘ tx) j
  eqZX : x zx = S.Z (x ∘ tx)
  eqPY : ∀ l j, x (py l j) = S.E l (x ∘ ty l) j - S.P (x ∘ th l) j
  eqZY : ∀ l, x (zy l) = -S.Z (x ∘ th l)
  eqR : ∀ l b, x (rr l b) = S.R l (x ∘ ty l) b
  readout : ∀ l, S.d₀ (x ∘ th l) = S.d₀ (x ∘ ty l) + (ξ:ℝ) * S.d l (x ∘ ty l)

theorem rows (ξ : ℚ) (x : Vec (Space p I J)) : (∀ d, check S ξ d x = 0) ↔ Rows S ξ x := by
  constructor
  · intro h
    have hX d := h (.inl d)
    have hY l d := h (.inr (l,d))
    exact ⟨fun d => hX (.inl d), fun l d => hY l (.inl d), fun l d => hY l (.inr (.inl d)),
      fun j => sub_eq_zero.mp (hX (.inr (.inl j))), sub_eq_zero.mp (hX (.inr (.inr ()))),
      fun l j => sub_eq_zero.mp (hY l (.inr (.inr (.inl j)))),
      fun l => sub_eq_zero.mp (hY l (.inr (.inr (.inr (.inl ()))))),
      fun l b => sub_eq_zero.mp (hY l (.inr (.inr (.inr (.inr (.inl b)))))),
      fun l => sub_eq_zero.mp (hY l (.inr (.inr (.inr (.inr (.inr ()))))))⟩
  rintro h ((d|j|⟨⟩)|⟨l,d|d|j|⟨⟩|b|⟨⟩⟩)
  · exact h.quietX d
  · exact sub_eq_zero.mpr (h.eqPX j)
  · exact sub_eq_zero.mpr h.eqZX
  · exact h.quietY l d
  · exact h.quietH l d
  · exact sub_eq_zero.mpr (h.eqPY l j)
  · exact sub_eq_zero.mpr (h.eqZY l)
  · exact sub_eq_zero.mpr (h.eqR l b)
  exact sub_eq_zero.mpr (h.readout l)

-- Share the generated equations across downstream imports.
attribute [local simp] checkY.eq_1

end SwitchingUES.Supplement.Column
