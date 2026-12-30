module

public import SwitchingUES.Proof.LineCriterion

/-! Rational linear forms and rational affine matrix pencils on arbitrary finite index sets. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

abbrev Vec (I : Type) := I → ℝ
abbrev Law := ℝ → ℝ
abbrev FieldOp (I : Type) := ℝ → Vec I → Vec I

def Form (f : Vec I → ℝ) : Prop :=
  ∃ a : I → ℚ, ∀ x, f x = ∑ i, (a i : ℝ) * x i

variable {f g : Vec I → ℝ}

namespace Form

theorem zero : Form (fun _ : Vec I => 0) := ⟨fun _ => 0,by simp⟩

theorem get (j : I) : Form (fun x : Vec I => x j) := by
  classical
  exact ⟨fun i => if j = i then 1 else 0,fun x => by simp [apply_ite,ite_mul]⟩

theorem add (h : Form f) (k : Form g) : Form (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,fun x => by simp [ha,hb,add_mul,Finset.sum_add_distrib]⟩

theorem mul (r : ℚ) (h : Form f) : Form (fun x => (r:ℝ) * f x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨fun i => r * a i,fun x => by simp [ha,Finset.mul_sum,mul_assoc]⟩

theorem neg (h : Form f) : Form (fun x => -f x) := by simpa using mul (-1) h

theorem sub (h : Form f) (k : Form g) : Form (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {A : Type} {u : A → Vec I → ℝ} (s : Finset A) (h : ∀ i ∈ s, Form (u i)) :
    Form (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp {u : Vec J → Vec I} (h : Form f) (b : ∀ i, Form (fun x => u x i)) :
    Form (fun x => f (u x)) := by
  obtain ⟨a,ha⟩ := h
  simp only [ha]
  exact sum _ (fun i _ => mul _ (b i))

theorem restrict (h : Form f) (e : I → J) : Form (fun x : Vec J => f (x ∘ e)) :=
  h.comp (u := fun x => x ∘ e) (fun _ => get _)

theorem at_zero (h : Form f) : f 0 = 0 := by
  obtain ⟨_,h⟩ := h
  simp [h]

theorem scale (h : Form f) (r : ℝ) (x : Vec I) : f (r • x) = r * f x := by
  obtain ⟨a,h⟩ := h
  simp only [h, Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Form

def Aff (g : ℝ → Vec I → ℝ) :=
  ∃ a b, Form a ∧ Form b ∧ ∀ v x, g v x = a x + v * b x

def Pencil (A : FieldOp I) := ∀ i, Aff (fun v x => A v x i)

namespace Aff
variable {G H : ℝ → Vec I → ℝ}

theorem const (h : Form f) : Aff (fun _ => f) :=
  ⟨_,_,h,.zero,by simp⟩

theorem slope (h : Form f) : Aff (fun v x => v * f x) :=
  ⟨_,_,.zero,h,by simp⟩

theorem add (h : Aff G) (k : Aff H) : Aff (fun v x => G v x + H v x) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  exact ⟨_,_,ha.add hc,hb.add hd,fun v x => by dsimp only; rw [h,k]; ring⟩

theorem neg (h : Aff G) : Aff (fun v x => -G v x) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact ⟨_,_,ha.neg,hb.neg,fun v x => by dsimp only; rw [h]; ring⟩

theorem sub (h : Aff G) (k : Aff H) : Aff (fun v x => G v x - H v x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem restrict (h : Aff G) (e : I → J) :
    Aff (fun v (x : Vec J) => G v (x ∘ e)) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact ⟨_,_,ha.restrict e,hb.restrict e,fun _ _ => h _ _⟩

theorem at_rat (h : Aff G) (v : ℚ) : Form (G v) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  rw [show G v = _ from funext (h v)]
  exact ha.add (.mul v hb)

theorem interp (h : Aff G) (v : ℝ) (x : Vec I) :
    G v x = (1-2*v) * G 0 x + (2*v) * G (1/2) x := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  rw [h,h,h]
  ring

theorem scale (h : Aff G) (v r : ℝ) (x : Vec I) : G v (r • x) = r * G v x := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  rw [h,h,ha.scale,hb.scale]
  ring

theorem at_zero (h : Aff G) (v : ℝ) : G v 0 = 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  simp [h,ha.at_zero,hb.at_zero]

end Aff

end SwitchingUES.Pencils
