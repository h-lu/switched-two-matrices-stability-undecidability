module

public import SwitchingSupplement.Proof.RowTables
public import SwitchingSupplement.Proof.Panels

/-! Both universal separation requirements at fixed degree are semidecidable, by the damped UES test on rational pairs. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves Dynamics Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {n m r : ℕ}

def cut (w : Tuple m (GridIx n)) (T : Tensor (m+1) (GridIx n)) := T (Fin.cons Waves.base w)

def evenRow (w : Tuple (m+1) (GridIx n)) (T : Tensor (m+1) (GridIx n)) :=
  (flipSign signs w:ℝ) * T w - T w

def fixed (_ : Unit) (T : Tensor (m+1) (GridIx n)) := T (fun _ => Waves.base)

theorem form_elim {I J K : Type} [Fintype I] {F : J → Vec I → ℝ} {G : K → Vec I → ℝ}
    (u : ∀ j, Form (F j)) (v : ∀ j, Form (G j)) : ∀ j, Form (Sum.elim F G j)
  | .inl i => u i
  | .inr i => v i

theorem free_elim {I J K : Type} (F : J → Vec I → ℝ) (G : K → Vec I → ℝ) (x : Vec I) :
    free (Sum.elim F G) x ↔ free F x ∧ free G x := by
  simp [free,Sum.forall]

theorem fEven : ∀ w, Form (evenRow (m := m) (n := n) w) :=
  fun w => (Form.mul _ (.get w)).sub (.get w)

theorem fFixed : ∀ w, Form (fixed (m := m) (n := n) w) := fun _ => .get _

theorem fCut : ∀ w, Form (cut (m := m) (n := n) w) := fun _ => .get _

theorem blindEven (T : Tensor (m+1) (GridIx n)) :
    free (Sum.elim evenRow fixed) T ↔ blind Waves.base signs true T := by
  simp [blind,free,evenRow,fixed,sub_eq_zero]

variable {X : Type} [Context X] {n m r : X → ℕ} {U : (x : X) → Bank (n x)}
  {W : (x : X) → TestRows (GridIx (n x)) (m x+1) (r x)}

theorem readCut : Reads fun x => cut (m := m x) (n := n x) := by
  constructor
  intro Y _ r T hr h
  exact h.get Uniform.base (cBase.cons Uniform.index)

theorem readFixed (hm : C m) : Reads fun x => fixed (m := m x) (n := n x) := by
  constructor
  intro Y _ r T hr h
  exact h.get Uniform.base (M.ofFn (hm.natSucc.restrict (hr.comp Uniform.base)) cBase)

theorem readEven (hm : C m) : Reads fun x => evenRow (m := m x) (n := n x) := by
  constructor
  intro Y _ r T hr h
  have a := Uniform.base (I := fun y => Tuple (m (r y)+1) (GridIx (n (r y))))
  have b := cFlip (n := fun z => n (r z.1)) (hm.natSucc.restrict (hr.comp a)) Uniform.index
  exact (b.mul h).sub h

theorem separations [Ground X] (hn : C n) (hm : C m) (hr : C r) (hf : Freq U)
    (w : RowTable W) : Uniform.Semi fun x => ∀ b, separates (U x).grid Waves.base signs (W x) b := by
  have ix := (Harmonic.grid hn).power hm.natSucc
  have a := (gridOp hn hf).tensor hm.natSucc
  have f := w.reads ix
  have g (x) i := form (W x i)
  have h (x) := tensor_aff (U x).grid_aff (m x+1)
  have sk (x) := tensor_skew (n := m x+1) (U x).grid_skew
  have c := observe a (f.add readCut) ((Uniform.Listed.fin hr).sum ((Harmonic.grid hn).power hm))
    ix h (fun x => form_elim (g x) fCut) sk
  have s := observe a (f.add ((readEven hm).add (readFixed hm)))
    ((Uniform.Listed.fin hr).sum (ix.sum (.fixed Unit))) ix h
    (fun x => form_elim (g x) (form_elim fEven fFixed)) sk
  refine (c.and s).congr fun x => ?_
  simp only [Bool.forall_bool,detects,free_elim,← blindEven,separates]
  rfl

end SwitchingUES.Supplement.Lift
