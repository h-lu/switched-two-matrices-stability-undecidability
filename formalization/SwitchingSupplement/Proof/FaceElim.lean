module

public import SwitchingSupplement.Proof.Polytope

/-! Fourier–Motzkin elimination for real unknowns. All resulting affine coefficients stay in the input field. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Faces


open scoped Classical

theorem one_variable {ι : Type} (F : Finset ι) (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i ∈ F, 0 ≤ a i + b i * t) ↔
    (∀ i ∈ F, b i = 0 → 0 ≤ a i) ∧
    (∀ i ∈ F, 0 < b i → ∀ j ∈ F, b j < 0 → 0 ≤ b i * a j - b j * a i) := by
  constructor
  · rintro ⟨t,h⟩
    constructor
    · intro i hi e; simpa [e] using h i hi
    intro i hi u j hj v
    linarith [mul_nonneg u.le (h j hj),mul_nonpos_of_nonpos_of_nonneg v.le (h i hi)]
  rintro ⟨flat,cmp⟩
  let f (i : ι) := -a i / b i
  let L := F.filter (fun i => 0 < b i)
  let U := F.filter (fun i => b i < 0)
  by_cases l : L.Nonempty
  · obtain ⟨i,hi,v⟩ := L.exists_max_image f l
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    refine ⟨f i,fun j hj => ?_⟩
    rcases lt_trichotomy (b j) 0 with e|e|e
    · have h : b i * f i = -a i := mul_div_cancel₀ _ hp.ne'
      apply nonneg_of_mul_nonneg_right _ hp
      linarith [cmp i hi hp j hj e,congrArg (b j * ·) h]
    · simpa [e] using flat j hj e
    have h := (div_le_iff₀ e).mp (v j (Finset.mem_filter.mpr ⟨hj,e⟩))
    linarith
  by_cases u : U.Nonempty
  · obtain ⟨i,_,v⟩ := U.exists_min_image f u
    refine ⟨f i,fun j hj => ?_⟩
    rcases lt_trichotomy (b j) 0 with e|e|e
    · have h := (le_div_iff_of_neg e).mp (v j (Finset.mem_filter.mpr ⟨hj,e⟩))
      linarith
    · simpa [e] using flat j hj e
    exact (l ⟨j,Finset.mem_filter.mpr ⟨hj,e⟩⟩).elim
  refine ⟨0,fun j hj => ?_⟩
  have e : b j = 0 := le_antisymm (le_of_not_gt fun hp => l ⟨j,Finset.mem_filter.mpr ⟨hj,hp⟩⟩)
    (le_of_not_gt fun hn => u ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩)
  simpa using flat j hj e

variable {p k : ℕ} {R : Type} [Field R] [Algebra R ℝ]

structure Row (p k : ℕ) (R : Type) where
  f : Aff p R
  c : Fin k → R

namespace Row

def val (u : Row p k R) (s : Point p) (w : Fin k → ℝ) :=
  u.f.eval s + ∑ i, algebraMap R ℝ (u.c i) * w i

def tail (u : Row p (k+1) R) : Row p k R := ⟨u.f,Fin.tail u.c⟩
def head (u : Row p (k+1) R) : ℝ := algebraMap R ℝ (u.c 0)

def combine (u v : Row p (k+1) R) : Row p k R :=
  ⟨⟨u.c 0 * v.f.bias - v.c 0 * u.f.bias,
    fun j => u.c 0 * v.f.slope j - v.c 0 * u.f.slope j⟩,
    fun j => u.c 0 * v.tail.c j - v.c 0 * u.tail.c j⟩

theorem val_split (u : Row p (k+1) R) (s : Point p) (w : Fin k → ℝ) (t : ℝ) :
    u.val s (Fin.cons t w) = u.tail.val s w + u.head*t := by
  rw [val,Fin.sum_univ_succ]
  simp only [val,head,tail,Fin.tail,Fin.cons_zero,Fin.cons_succ]
  ring

theorem val_combine (u v : Row p (k+1) R) (s : Point p) (w : Fin k → ℝ) :
    (combine u v).val s w = u.head * v.tail.val s w - v.head * u.tail.val s w := by
  simp only [val,combine,head,Aff.eval,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,
    mul_add,Finset.mul_sum,mul_assoc,tail]
  ring

def step (F : Finset (Row p (k+1) R)) : Finset (Row p k R) :=
  (F.filter fun u => u.head = 0).image tail ∪
    ((F.filter fun u => 0 < u.head) ×ˢ (F.filter fun u => u.head < 0)).image
      (fun z => combine z.1 z.2)

theorem step_iff (F : Finset (Row p (k+1) R)) (s : Point p) (w : Fin k → ℝ) :
    (∃ t : ℝ, ∀ u ∈ F, 0 ≤ u.val s (Fin.cons t w)) ↔ ∀ u ∈ step F, 0 ≤ u.val s w := by
  simp_rw [val_split]
  rw [one_variable F (fun u => u.tail.val s w) head]
  simp only [step,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_filter,
    Prod.forall,Finset.mem_product,val_combine,and_imp]
  aesop

theorem eliminate (F : Finset (Row p k R)) :
    ∃ G : Finset (Aff p R), ∀ s : Point p,
      (∃ w : Fin k → ℝ, ∀ u ∈ F, 0 ≤ u.val s w) ↔ ∀ f ∈ G, 0 ≤ f.eval s := by
  induction k with
  | zero =>
    refine ⟨F.image Row.f,fun s => ?_⟩
    simp [val]
  | succ k ih =>
    obtain ⟨G,g⟩ := ih (step F)
    refine ⟨G,fun s => ?_⟩
    rw [← g]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨Fin.tail w,(step_iff _ _ _).mp ⟨w 0,by rwa [Fin.cons_self_tail]⟩⟩
    rintro ⟨w,h⟩
    obtain ⟨t,z⟩ := (step_iff _ _ _).mpr h
    exact ⟨Fin.cons t w,z⟩

end Row

end SwitchingUES.Supplement.Faces
