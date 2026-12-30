module

public import SwitchingSupplement.Proof.Tones
public import SwitchingSupplement.Proof.Detector

/-! The concrete output array on the power tensor. Rows enforce symmetry, parity, and all quadratic multiples of the finite tests. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves
open scoped Classical

variable {I : Type} [Fintype I]

theorem skew_fixed {A : FieldOp I} {h : I} (ha : Pencil A)
    (sk : ∀ r x, ∑ i, x i * A r x i = 0) (e : ∀ r x, A r x h = 0)
    (r : ℝ) (x y : Vec I) (he : ∀ i, i ≠ h → x i = y i) : A r x = A r y := by
  have p (x z : Vec I) : (∑ i, z i * A r x i) + ∑ i, x i * A r z i = 0 := by
    have b := sk r (z+x)
    have add (i) : A r (z+x) i = A r z i + A r x i := aff_plus (ha i) _ _ _
    simp only [add,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,sk,zero_add,add_zero] at b
    exact (add_comm _ _).trans b
  funext i
  have a := p x (pin i)
  have b := p y (pin i)
  have eq : (∑ j, x j * A r (pin i) j) = ∑ j, y j * A r (pin i) j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases g : j = h
    · rw [g,e,mul_zero,mul_zero]
    rw [he j g]
  rw [eq] at a
  have k := add_right_cancel (a.trans b.symm)
  simpa [Pencils.pin,ite_mul] using k

abbrev Space (n m : ℕ) := Tuple (grade m) (GridIx n)
abbrev Out (n m r : ℕ) := (Space n m × Space n m) ⊕ Space n m ⊕
    GridIx n × GridIx n × Fin r

variable {n k m r d : ℕ} {W : TestRows (GridIx n) (m+1) r}

def symRow (z : Space n m × Space n m) (x : Vec (Space n m)) :=
  if Tensors.index z.1 = Tensors.index z.2 then x z.1 - x z.2 else 0

def output (W : TestRows (GridIx n) (m+1) r) : Out n m r → Vec (Space n m) → ℝ :=
  Sum.elim symRow (Sum.elim evenRow (fun z x => act (W z.2.2) (x ∘ insert z.1 z.2.1)))

theorem rat_output (W : TestRows (GridIx n) (m+1) r) (j : Out n m r) :
    Form (output W j) := by
  rcases j with a|b|⟨i,j,k⟩
  · change Form (fun x => symRow a x)
    by_cases h : Tensors.index a.1 = Tensors.index a.2
    · simp only [symRow,h,ite_true]; exact (Form.get _).sub (.get _)
    simp only [symRow,h,ite_false]; exact .zero
  · exact fEven b
  exact (form (W k)).restrict (insert i j)

theorem output_eq (x : Vec (Space n m)) :
    (∀ j, output W j x = 0) ↔ screen W signs x := by
  simp only [output,Sum.forall,Sum.elim_inl,Sum.elim_inr,Prod.forall,symRow,evenRow,
    ite_eq_right_iff,sub_eq_zero,screen,Symm,zeroes]

def key : Space n m := fun _ => Waves.base
def atCell (i : GridIx n) : Space n m := Fin.cons i (fun _ => Waves.base)

theorem fix_key (U : Bank n) (r : ℝ) (x : Vec (Space n m)) :
    tensor U.grid (grade m) r x key = 0 := by
  simp [tensor,key,Bank.grid,kron,Bank.left,tick,Waves.base]

def machine (U : Bank n) (j : Fin (d+1) → Fin n)
    (W : TestRows (GridIx n) (m+1) r) (R : BankRows d n (grade m)) :
    Detector (d+1) (Space n m) (Ax n) (Out n m r) where
  U := U.chain
  freq i := U.w (j i)
  K := tensor U.grid (grade m)
  pencil := tensor_aff U.grid_aff _
  skew := tensor_skew U.grid_skew
  key := key
  constant := fix_key U
  insensitive := skew_fixed (tensor_aff U.grid_aff _) (tensor_skew U.grid_skew) (fix_key U)
  C := output W
  P x i := x (atCell (cell i,none))
  Z x := x (atCell (zcell,none))
  E i x a := if a.1 = j i then act (R (spoke i a.2)) x else 0
  R i x b := act (R (spoke i b)) x
  d₀ := act (R root)
  d i := act (R (port i))
  ratC := rat_output _
  ratP _ := .get _
  ratZ := .get _
  ratE i a := by
    by_cases h : a.1 = j i
    · simp only [h,ite_true]; exact form _
    simp only [h,ite_false]; exact .zero
  ratR _ _ := form _
  rat₀ := form _
  ratD _ := form _

variable {U : Bank n} {j : Fin (d+1) → Fin n} {R : BankRows d n (grade m)}
  {v : Law} {x : ℝ → Vec (Space n m)}

theorem quiet_iff : (machine U j W R).Quiet v x ↔ quiet W signs U.grid v x :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => output_eq _)

end SwitchingUES.Supplement.Lift
