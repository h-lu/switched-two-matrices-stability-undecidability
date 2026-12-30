module

public import SwitchingUES.Proof.Motions

/-! Attach one coordinate per output using the negative transpose and damping minus identity. Output rows do not mix metric groups. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

open scoped Classical

structure Core (I D : Type) [Fintype I] [Fintype D] where
  free : Scheme I
  C : D → Vec I → ℝ
  rational : ∀ d, Form (C d)
  group : D → Bool
  within : ∀ i d, free.Y i ≠ group d → C d (pin i) = 0
  balance : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v x,
    ∑ i, wt (free.Y i) s * x i * free.act s v x i = 0

namespace Core

variable (G : Core I D)

def adj (y : Vec D) (i : I) := ∑ d, G.C d (pin i) * y d

theorem adj_form (i : I) : Form (fun y => G.adj y i) := by
  refine ⟨fun d => (G.rational d).choose i,fun x => ?_⟩
  exact Finset.sum_congr rfl (fun d _ => by rw [(G.rational d).pin_coeff])

theorem adj_zero (i : I) : G.adj 0 i = 0 := (G.adj_form i).at_zero

def drift (v : ℝ) (z : Vec (I ⊕ D)) : Vec (I ⊕ D) :=
  Sum.elim (fun i => G.free.A v (z ∘ Sum.inl) i - G.adj (z ∘ Sum.inr) i)
    (fun d => G.C d (z ∘ Sum.inl) - z (.inr d))

def scheme : Scheme (I ⊕ D) where
  Y := Sum.elim G.free.Y G.group
  row := .inl G.free.row
  col := .inl G.free.col
  rowY := G.free.rowY
  colX := G.free.colX
  A := G.drift
  aff := by
    rintro (i|d)
    · exact ((G.free.aff i).restrict Sum.inl).sub
        (.const ((G.adj_form i).restrict Sum.inr))
    · exact .const (((G.rational d).restrict Sum.inl).sub (.get (Sum.inr d)))
  vacancy := by
    intro v
    have a : pin (Sum.inl (β := D) G.free.col) ∘ Sum.inl = pin G.free.col := by
      ext i; simp [pin]
    have b : pin (Sum.inl G.free.col) ∘ (Sum.inr : D → I ⊕ D) = 0 := by
      ext i; simp [pin]
    simp [drift,a,b,G.free.vacancy,G.adj_zero]

theorem left (s v : ℝ) (z : Vec (I ⊕ D)) (i) :
    G.scheme.act s v z (.inl i) =
      G.free.act s v (z ∘ Sum.inl) i - G.adj (z ∘ Sum.inr) i := by
  simp only [Scheme.act,scheme,drift,Sum.elim_inl,Sum.inl.injEq, Function.comp_apply]
  ring

theorem right (s v : ℝ) (z : Vec (I ⊕ D)) (d) :
    G.scheme.act s v z (.inr d) = G.C d (z ∘ Sum.inl) - z (.inr d) := by
  simp [Scheme.act,scheme,drift]

theorem cancel (s : ℝ) (x : Vec I) (y : Vec D) :
    (∑ i, wt (G.free.Y i) s * x i * G.adj y i) =
    ∑ d, wt (G.group d) s * y d * G.C d x := by
  simp only [adj,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(G.rational d).on_basis x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : G.free.Y i = G.group d
  · rw [h]; ring
  · rw [G.within _ _ h]; ring

def loss (s : ℝ) (z : Vec (I ⊕ D)) := ∑ d, wt (G.group d) s * (z (.inr d))^2

theorem identity (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (v : ℝ) (z : Vec (I ⊕ D)) :
    (∑ i, wt (G.scheme.Y i) s * z i * G.scheme.act s v z i) = -G.loss s z := by
  rw [Fintype.sum_sum_type]
  simp only [G.left,G.right,mul_sub,Finset.sum_sub_distrib]
  change (∑ i, wt (G.free.Y i) s * (z ∘ Sum.inl) i * G.free.act s v (z ∘ Sum.inl) i) -
    (∑ i, wt (G.free.Y i) s * (z ∘ Sum.inl) i * G.adj (z ∘ Sum.inr) i) +
    ((∑ d, wt (G.group d) s * (z ∘ Sum.inr) d * G.C d (z ∘ Sum.inl)) -
      ∑ d, wt (G.group d) s * z (.inr d) * z (.inr d)) = _
  rw [G.balance _ hs,G.cancel]
  simp only [loss,sq,← mul_assoc, Function.comp_apply]
  ring

theorem weight_pos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (b : Bool) : 0 < wt b s := by
  have h := hs.1
  unfold wt
  split <;> positivity

theorem loss_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (z : Vec (I ⊕ D)) :
    0 ≤ G.loss s z :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (weight_pos hs _).le (sq_nonneg _))

theorem loss_eq_zero {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (z : Vec (I ⊕ D)) :
    G.loss s z = 0 ↔ z ∘ Sum.inr = 0 := by
  constructor
  · intro h
    funext d
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (weight_pos hs (G.group i)).le (sq_nonneg (z (.inr i))))).mp h d
      (Finset.mem_univ d)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (weight_pos hs _).ne')
  · intro h
    apply Finset.sum_eq_zero
    intro d _
    have e : z (.inr d) = 0 := congrFun h d
    rw [e]; ring

end Core
end SwitchingUES.Pencils
