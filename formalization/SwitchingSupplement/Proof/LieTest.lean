module

public import SwitchingSupplement.Proof.PairCode

/-! A finite real formula for generation of the full matrix Lie algebra. Every Lie subalgebra is the fixed space of some linear operator. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.LieTest


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Probe (n : ℕ) := Cell n × Cell n → ℝ

variable {n : ℕ}
def flatten (A : Mat n ℝ) (i : Cell n) := A i.1 i.2
def sq (x : Cell n → ℝ) : Mat n ℝ := Matrix.of fun i j => x (i,j)

def fixes (f : Probe n) (A : Mat n ℝ) :=
  ∀ i : Cell n, ∑ j, f (i,j) * flatten A j = flatten A i

def closes (f : Probe n) :=
  ∀ x y : Cell n → ℝ, fixes f (sq x) → fixes f (sq y) →
    fixes f (sq x * sq y - sq y * sq x)

def complete (A : Family 2 n) :=
  ∀ f : Probe n, closes f → (∀ j, fixes f (A j)) → ∀ x, fixes f (sq x)

def sub (f : Probe n) (h : closes f) : LieSubalgebra ℝ (Mat n ℝ) where
  carrier := {x | fixes f x}
  zero_mem' := by simp [fixes,flatten]
  add_mem' := by
    intro x y hx hy i
    change fixes f x at hx
    change fixes f y at hy
    simp only [flatten,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    change fixes f x at hx
    change (∑ j, f (i,j) * (c * flatten x j)) = c * flatten x i
    simp_rw [mul_left_comm _ c,← Finset.mul_sum,hx i]
  lie_mem' := fun {x y} hx hy => h (flatten x) (flatten y) hx hy

def elem (a : Cell n) : Mat n ℝ := Matrix.of fun i j => if a = (i,j) then 1 else 0

theorem expansion (x : Mat n ℝ) : ∑ i, flatten x i • elem i = x := by
  ext i j
  simp [Matrix.sum_apply,elem,flatten,mul_ite]

theorem fixed_space (L : LieSubalgebra ℝ (Mat n ℝ)) : ∃ f, ∀ x, fixes f x ↔ x ∈ L := by
  obtain ⟨Q,hQ⟩ := L.toSubmodule.exists_isCompl
  let P := L.toSubmodule.projection Q hQ
  refine ⟨fun z => flatten (P (elem z.2)) z.1,fun x => ?_⟩
  have a : P x = x ↔ x ∈ L := Submodule.projection_eq_self_iff hQ x
  rw [← a]
  have b : P x = ∑ i, flatten x i • P (elem i) := by
    conv_lhs => rw [← expansion x]
    rw [map_sum]; simp
  rw [b,← Matrix.ext_iff]
  simp only [fixes,Prod.forall,flatten,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact forall_congr' fun _ => forall_congr' fun _ => by simp only [mul_comm]

theorem iff_complete (A : Family 2 n) : Generates A ↔ complete A := by
  constructor
  · intro g f h b x
    have le : LieSubalgebra.lieSpan ℝ (Mat n ℝ) (range A) ≤ sub f h :=
      LieSubalgebra.lieSpan_le.mpr (by rintro _ ⟨i,rfl⟩; exact b i)
    rw [show LieSubalgebra.lieSpan ℝ (Mat n ℝ) (range A) = ⊤ from g] at le
    exact le (show sq x ∈ (⊤ : LieSubalgebra ℝ (Mat n ℝ)) from trivial)
  intro h
  let L := LieSubalgebra.lieSpan ℝ (Mat n ℝ) (range A)
  obtain ⟨f,e⟩ := fixed_space L
  have c : closes f := fun x y hx hy => (e _).mpr (L.lie_mem ((e _).mp hx) ((e _).mp hy))
  have b (j) : fixes f (A j) := (e _).mpr (LieSubalgebra.subset_lieSpan (mem_range_self j))
  exact eq_top_iff.mpr fun x _ => (e _).mp (h _ c b (flatten x))

end SwitchingUES.Supplement.LieTest
