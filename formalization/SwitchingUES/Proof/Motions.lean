module

public import SwitchingUES.Proof.Control

/-! Coordinate equations, with a single exceptional null set for all coordinates. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

def AC (f : Law) := ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T

def Regular {I : Type} (x : ℝ → Vec I) := ∀ i, AC (fun t => x t i)

def DAt {I : Type} (x : ℝ → Vec I) (y : Vec I) (t : ℝ) :=
  ∀ i, HasDerivAt (fun r => x r i) (y i) t

structure Motion {I : Type} (A : FieldOp I) (v : Law) (x : ℝ → Vec I) : Prop where
  ac : Regular x
  der : ∀ᵐ t ∂time, DAt x (A (v t) (x t)) t

variable {a b : Law} {x : ℝ → Vec I} {v : Law} {t : ℝ}

theorem AC.zero : AC (fun _ => 0) := fun _ _ => const_ac _ _ _
theorem AC.add (h : AC a) (k : AC b) : AC (fun t => a t + b t) := fun _ ht => (h _ ht).add (k _ ht)
theorem AC.sub (h : AC a) (k : AC b) : AC (fun t => a t - b t) := fun _ ht => (h _ ht).sub (k _ ht)
theorem AC.mul (h : AC a) (k : AC b) : AC (fun t => a t * b t) := fun _ ht => (h _ ht).mul (k _ ht)
theorem AC.scale (h : AC a) (c : ℝ) : AC (fun t => c * a t) := fun _ ht => (h _ ht).const_mul c
theorem AC.neg (h : AC a) : AC (fun t => -a t) := by simpa using h.scale (-1)

omit [Fintype I] in
theorem Regular.scale (h : Regular x) (c : ℝ) : Regular (fun t => c • x t) :=
  fun i => (h i).scale c

theorem Form.ac {f : Vec I → ℝ} (h : Form f) (hx : Regular x) :
    AC (fun t => f (x t)) := by
  obtain ⟨a,ha⟩ := h
  intro T ht
  simp only [ha]
  exact sum_ac _ (fun i _ => ((hx i) _ ht).const_mul _)

theorem Motion.scale {A : FieldOp I} (h : Motion A v x) (hp : Pencil A) (c : ℝ) :
    Motion A v (fun t => c • x t) := by
  refine ⟨h.ac.scale c,?_⟩
  filter_upwards [h.der] with t ht
  intro i
  exact ((hp i).scale (v t) c (x t)).symm ▸ (ht i).const_mul c

omit [Fintype I] in
private theorem acsum {E : Type} [NormedAddCommGroup E] {f : I → ℝ → E}
    {T : ℝ} (u : Finset I) (h : ∀ i, AbsolutelyContinuousOnInterval (f i) 0 T) :
    AbsolutelyContinuousOnInterval (fun r => ∑ i ∈ u, f i r) 0 T := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using const_ac (0 : E) 0 T
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Regular.ac (h : Regular x) (T : ℝ) (ht : 0 ≤ T) :
    AbsolutelyContinuousOnInterval x 0 T := by
  classical
  have key (i : I) : AbsolutelyContinuousOnInterval
      (fun r => (Pi.single i (x r i) : Vec I)) 0 T :=
    (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval
      (h i T ht)
  simpa only [Finset.univ_sum_single] using acsum Finset.univ key

theorem DAt.deriv {y : Vec I} (h : DAt x y t) : HasDerivAt x y t := by
  classical
  have key (i : I) : HasDerivAt (fun r => (Pi.single i (x r i) : Vec I))
      (Pi.single i (y i)) t :=
    (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i).hasFDerivAt.comp_hasDerivAt _ (h i)
  simpa only [Finset.univ_sum_single] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => key i)

namespace Scheme

variable (S : Scheme I) {s : ℝ} {B : ℝ → Mat (Fintype.card I) ℝ}

def pack (x : ℝ → Vec I) : ℝ → State (Fintype.card I) :=
  fun t => x t ∘ (num I).symm

theorem to_motion {z : ℝ → State (Fintype.card I)} (hz : Solves B z)
    (he : B =ᵐ[time] S.blend s ∘ v) : Motion (S.act s) v (fun t => z t ∘ num I) := by
  refine ⟨fun i T ht => index_ac (hz.1 _ ht) (num I i),?_⟩
  filter_upwards [hz.2,he] with t h ht
  intro i
  have a := index_derivative h (num I i)
  rw [ht,Function.comp_apply, S.action] at a
  exact a

theorem to_solves (h : Motion (S.act s) v x)
    (he : B =ᵐ[time] S.blend s ∘ v) : Solves B (pack x) := by
  have ac : Regular (pack x) := fun i => h.ac ((num I).symm i)
  refine ⟨ac.ac,?_⟩
  filter_upwards [h.der,he] with t ht hb
  apply DAt.deriv
  intro j
  obtain ⟨i,rfl⟩ := (num I).surjective j
  rw [hb,Function.comp_apply,S.action]
  have hp (r) : pack x r ∘ num I = x r := by ext; simp [pack]
  rw [hp]
  simpa only [pack,Function.comp_apply,Equiv.symm_apply_apply] using ht i

end Scheme
end SwitchingUES.Pencils
