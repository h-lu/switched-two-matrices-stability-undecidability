module

public import SwitchingSupplement.Proof.Evaluation

public import SwitchingSupplement.Proof.Endpoints

/-! Rational affine rows with parameter dependence confined to the second mode. All operations act on actual real state vectors. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


open Pencils Dynamics
open scoped Classical
variable {p n : ℕ} {I J : Type} [Fintype I] [Fintype J]

def Layer (f : Point p → ℝ → Vec I → ℝ) : Prop :=
  ∃ a : ℝ → Vec I → ℝ, ∃ b : Fin p → Vec I → ℝ,
    Pencils.Aff a ∧ (∀ i, Form (b i)) ∧
    ∀ s v x, f s v x = a v x + ∑ i, s i * (v * b i x)

namespace Layer
variable {f g : Point p → ℝ → Vec I → ℝ}

theorem ordinary {a : ℝ → Vec I → ℝ} (h : Pencils.Aff a) :
    Layer (fun _ : Point p => a) := ⟨a,fun _ _ => 0,h,fun _ => .zero,by simp⟩

theorem const {a : Vec I → ℝ} (h : Form a) :
    Layer (fun (_ : Point p) (_ : ℝ) => a) := ordinary (.const h)

theorem slope {a : Vec I → ℝ} (h : Form a) :
    Layer (fun (_ : Point p) v x => v * a x) := ordinary (.slope h)

theorem zero : Layer (fun (_ : Point p) _ (_ : Vec I) => 0) := const .zero

theorem get (i : I) : Layer (fun (_ : Point p) _ (x : Vec I) => x i) := const (.get i)

theorem site (i : Fin p) {a : Vec I → ℝ} (h : Form a) :
    Layer (fun (s : Point p) v x => s i * (v * a x)) := by
  refine ⟨fun _ _ => 0,fun j => if j = i then a else (fun _ => 0),.const .zero,?_,?_⟩
  · intro j; dsimp only; split
    · exact h
    exact .zero
  simp [ite_apply,mul_ite]

theorem add (h : Layer f) (k : Layer g) :
    Layer (fun s v x => f s v x + g s v x) := by
  obtain ⟨a,b,u,w,e⟩ := h
  obtain ⟨c,d,q,r,y⟩ := k
  refine ⟨_,_,u.add q,fun i => (w i).add (r i),fun s v x => ?_⟩
  dsimp only
  simp only [e,y,mul_add,Finset.sum_add_distrib]
  ring

theorem neg (h : Layer f) : Layer (fun s v x => -f s v x) := by
  obtain ⟨a,b,u,w,e⟩ := h
  refine ⟨_,_,u.neg,fun i => (w i).neg,fun s v x => ?_⟩
  simp [e,Finset.sum_neg_distrib,add_comm]

theorem sub (h : Layer f) (k : Layer g) : Layer (fun s v x => f s v x - g s v x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem restrict (h : Layer f) (e : I → J) :
    Layer fun s v (x : Vec J) => f s v (x ∘ e) := by
  obtain ⟨a,b,u,w,q⟩ := h
  exact ⟨_,_,u.restrict e,fun i => (w i).restrict e,fun _ _ _ => q _ _ _⟩

theorem congr (h : Layer f) (e : ∀ s v x, f s v x = g s v x) : Layer g :=
  (show f = g by funext s v x; exact e s v x) ▸ h

theorem sum {U : Type} [Fintype U] {a : U → Point p → ℝ → Vec I → ℝ}
    (h : ∀ j, Layer (a j)) : Layer fun s v x => ∑ j, a j s v x := by
  suffices ∀ l : Finset U, Layer (fun s v x => ∑ j ∈ l, a j s v x) from this _
  intro l
  induction l using Finset.induction_on with
  | empty => simpa using zero (p := p) (I := I)
  | @insert i l hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem pin_rat {a : Vec I → ℝ} (h : Form a) (i : I) (j : J) :
    Form (fun y : Vec J => a (pin i) * y j) := by
  rw [h.pin_coeff i]
  exact Form.mul _ (.get j)

theorem transpose (h : Layer f) (i : I) (j : J) :
    Layer (fun s v (y : Vec J) => f s v (pin i) * y j) := by
  obtain ⟨a,b,⟨c,d,hc,hd,ea⟩,hb,e⟩ := h
  refine ⟨fun v (y : Vec J) => a v (pin i) * y j,
    fun l y => b l (pin i) * y j,⟨_,_,pin_rat hc i j,pin_rat hd i j,?_⟩,
    fun l => pin_rat (hb l) i j,?_⟩
  · intro v y; dsimp only; rw [ea]; ring
  intro s v y
  dsimp only
  rw [e,add_mul,Finset.sum_mul]
  simp only [mul_assoc]

theorem interp (h : Layer f) (s : Point p) (v : ℝ) (x : Vec I) :
    f s v x = (1-2*v) * f s 0 x + 2*v * f s (1/2) x := by
  obtain ⟨a,b,h,_,e⟩ := h
  simp only [e,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  rw [h.interp v x,mul_add,← add_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem basis (h : Layer f) (s : Point p) (v : ℝ) (x : Vec I) :
    f s v x = ∑ j, f s v (pin j) * x j := by
  obtain ⟨a,b,h,k,e⟩ := h
  simp only [e,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  rw [h.on_basis v x,add_right_inj,Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(k i).on_basis x]
  simp only [Finset.mul_sum,mul_assoc]

theorem entries (h : Layer f) (j : I) :
    (∃ q : ℚ, ∀ s, (q:ℝ) = f s 0 (pin j)) ∧
    ∃ z : Aff p ℚ, ∀ s, z.eval s = f s (1/2) (pin j) := by
  obtain ⟨a,b,h,k,e⟩ := h
  have c : Form (a 0) := by simpa using h.at_rat 0
  have u : Form (a (1/2)) := by simpa using h.at_rat (1/2)
  refine ⟨⟨c.choose j,fun s => by simp [e,c.pin_coeff]⟩,
    ⟨⟨u.choose j,fun i => (1/2:ℚ) * (k i).choose j⟩,fun s => ?_⟩⟩
  simp only [e,Aff.eval,eq_ratCast,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,u.pin_coeff]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [(k i).pin_coeff]; ring)

end Layer

end SwitchingUES.Supplement
