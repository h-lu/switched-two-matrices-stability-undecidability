module

public import SwitchingSupplement.Proof.GridOp

/-! Effective arrays of rational linear forms. Encode finite tables on arbitrary labelled indices. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open Pencils Lift FeedbackProof FeedbackProof.Eff

variable {X Y : Type} [Context X] [Context Y] {I J : X → Type}
  [∀ x, Named (I x)] [∀ x, Named (J x)] {r : Y → X}

def RowTable (W : (x : X) → J x → Row (I x)) :=
  RV fun x (a : J x × I x) => W x a.1 a.2

variable {W : (x : X) → J x → Row (I x)}

theorem RowTable.get (h : RowTable W) (hr : Over r) {i : (y : Y) → I (r y)}
    {j : (y : Y) → J (r y)} (hj : M j) (hi : M i) :
    C fun y => W (r y) (j y) (i y) :=
  RV.get (I := fun x => J x × I x) (u := fun x a => W x a.1 a.2) h hr (hj.tuple hi)

theorem RowTable.via (h : RowTable W) (hr : Over r) : RowTable fun y => W (r y) :=
  h.get (hr.comp base) index.left index.right

theorem RowTable.row (h : RowTable W) {j : ∀ x, J x} (hj : M j) :
    RV fun x => W x (j x) := h.get base (hj.restrict base) index

def unpack (I J : Type) [Named I] [Named J] (w : List ℚ) (j : J) (i : I) :=
  lookup w (j,i)

theorem RowTable.unpack {l : X → List ℚ} (h : C l) :
    RowTable (fun x => Uniform.unpack (I x) (J x) (l x)) :=
  RV.lookup (I := fun x => J x × I x) h

theorem pack {I J : Type} [Fintype I] [Fintype J] [Named I] [Named J] (W : J → Row I) :
    ∃ w, unpack I J w = W := by
  obtain ⟨l,e⟩ := store (fun x : J × I => W x.1 x.2)
  exact ⟨l,funext fun j => funext fun i => congrFun e (j,i)⟩

variable [∀ x, Fintype (I x)]

theorem RV.act {a : ∀ x, Row (I x)} {u : (x : X) → Vec (I x)}
    (h : RV a) (l : Listed I) (g : AV u) : Al fun x => Lift.act (a x) (u x) :=
  l.add (v := fun x i => (a x i:ℝ) * u x i) ((Al.rat h).mul g)

theorem RV.cAct {a : ∀ x, Row (I x)} {u : (x : X) → I x → ℂ}
    (h : RV a) (l : Listed I) (g : ZV u) : AZ fun x => Lift.cAct (a x) (u x) :=
  l.zadd (v := fun x i => (a x i:ℂ) * u x i) ((AZ.rat h).mul g)

theorem RowTable.reads (h : RowTable W) (l : Listed I) :
    Reads fun x j => act (W x j) :=
  ⟨fun r v => ((h.via (r.comp base)).row index).act (l.via (r.comp base)) (v.via base)⟩

variable {m : X → ℕ} {Q : (x : X) → Lift.Rows (I x) (m x)}

theorem RowTable.zeroes (h : RowTable Q) (l : Listed I) (c : C m)
    {u : (x : X) → Vec (I x)} (g : AV u) : Test fun x => Lift.zeroes (Q x) (u x) := by
  apply (Listed.fin c).every
  exact (Al.eq ((h.reads l).act Over.id g) Al.zero)

theorem RowTable.zeroC (h : RowTable Q) (l : Listed I) (c : C m)
    {u : (x : X) → I x → ℂ} (g : ZV u) : Test fun x => Lift.zeroC (Q x) (u x) := by
  apply (Listed.fin c).every
  exact (((h.via base).row index).cAct (l.via base) (g.via base)).eq AZ.zero

end SwitchingUES.Supplement.Uniform
