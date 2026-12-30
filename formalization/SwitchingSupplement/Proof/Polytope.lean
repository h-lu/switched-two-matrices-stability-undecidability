module

public import SwitchingSupplement.Proof.Evaluation
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Combination

/-! Barycentric coordinates, vertex lists and relative segments. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


variable {p k m n : ℕ} {P : Set (Point p)} {s t : Point p}

theorem Polytope.convex (h : Polytope P) : Convex ℝ P := by
  obtain ⟨V,rfl⟩ := h.2.2
  exact convex_convexHull _ _

theorem Polytope.finite (h : Polytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨V,rfl⟩ := h.2.2
  exact V.finite_toSet.subset extremePoints_convexHull_subset

theorem Polytope.hull (h : Polytope P) : convexHull ℝ (P.extremePoints ℝ) = P := by
  have he := closure_convexHull_extremePoints h.2.1 h.convex
  rwa [(h.finite.isCompact_convexHull ℝ).isClosed.closure_eq] at he

theorem Polytope.index (h : Polytope P) (hm : 0 < m) :
    ∃ k, 0 < k ∧ Nonempty (VertexIndex P m k) := by
  let : Fintype (P.extremePoints ℝ) := h.finite.fintype
  let : Nonempty (P.extremePoints ℝ) := (h.2.1.extremePoints_nonempty h.1).to_subtype
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨_,Fintype.card_pos,⟨(Fintype.equivFin _).symm⟩⟩

theorem Polytope.vertices (h : Polytope P) :
    ∃ k, ∃ v : Fin k → Point p, range v = P.extremePoints ℝ := by
  let : Fintype (P.extremePoints ℝ) := h.finite.fintype
  let e := (Fintype.equivFin ↥(P.extremePoints ℝ)).symm
  refine ⟨_,fun i => (e i).val,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property
  exact fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩

theorem barycentric {E : Type} [AddCommGroup E] [Module ℝ E]
    (v : Fin k → E) (x : E) :
    x ∈ convexHull ℝ (range v) ↔
    ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  constructor
  · suffices h : convexHull ℝ (range v) ⊆
        {z | ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = z} from
      fun hx => h hx
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      refine ⟨fun j => if j = i then 1 else 0,fun _ => by dsimp; split <;> simp,by simp,?_⟩
      simp [ite_smul]
    rintro x ⟨u,hu,su,rfl⟩ y ⟨w,hw,sw,rfl⟩ a b ha hb hs
    refine ⟨fun i => a*u i + b*w i,fun i => add_nonneg (mul_nonneg ha (hu i))
      (mul_nonneg hb (hw i)),?_,?_⟩
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,su,sw,mul_one,mul_one,hs]
    simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  rintro ⟨w,hw,hs,he⟩
  exact mem_convexHull_of_exists_fintype w v hw hs (fun _ => mem_range_self _) he

def beyond (s t : Point p) (d : ℝ) : Point p := (1+d) • s + (-d) • t

theorem beyond_segment {d : ℝ} (hd : 0 < d) :
    s ∈ openSegment ℝ t (beyond s t d) := by
  refine ⟨d/(1+d),1/(1+d),by positivity, by positivity,?_,?_⟩
  · field_simp
    ring
  ext i
  simp only [beyond,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem interior_extension (hs : s ∈ intrinsicInterior ℝ P) (ht : t ∈ P) :
    ∃ d : ℝ, 0 < d ∧ beyond s t d ∈ P := by
  obtain ⟨u,hu,rfl⟩ := mem_intrinsicInterior.mp hs
  let f : ℝ → affineSpan ℝ P := fun d =>
    ⟨AffineMap.lineMap (u : Point p) t (-d),
      AffineMap.lineMap_mem _ u.property (subset_affineSpan ℝ P ht)⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have e : f 0 = u := by
    ext i
    simp [f]
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), f d ∈ (Subtype.val ⁻¹' P) := by
    have g := cf.continuousAt (x := 0)
    rw [ContinuousAt,e] at g
    exact (g.mono_left nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.mp hu)
  obtain ⟨d,hd,hd'⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨d,hd', by simpa [f,AffineMap.lineMap_apply_module,beyond] using hd⟩

variable {R : Type} [Field R] [Algebra R ℝ]

theorem Aff.combo (f : Aff p R) (a b : ℝ) (h : a+b=1) (s t : Point p) :
    f.eval (a • s + b • t) = a*f.eval s + b*f.eval t := by
  simp only [Aff.eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  have e (c : Fin p → ℝ) (d : ℝ) :
      ∑ i, algebraMap R ℝ (f.slope i) * (d*c i) =
      ∑ i, d * (algebraMap R ℝ (f.slope i) * c i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e s a,e t b]
  linear_combination - algebraMap R ℝ f.bias * h

theorem matrix_combo (A : Table p m n R) (j : Fin m) (a b : ℝ) (h : a+b=1) (s t : Point p) :
    atPoint A (a • s + b • t) j = a • atPoint A s j + b • atPoint A t j := by
  ext u v
  exact (A j u v).combo a b h s t

theorem vertex_mem (A : Table p m n ℝ) (e : VertexIndex P m k)
    (hP : Polytope P) (hs : s ∈ P) (j : Fin m) :
    atPoint A s j ∈ convexHull ℝ (range (vertexList A e)) := by
  suffices H : P ⊆ {x | atPoint A x j ∈ convexHull ℝ (range (vertexList A e))} from H hs
  nth_rw 1 [← hP.hull]
  apply convexHull_min
  · intro x hx
    apply subset_convexHull ℝ _
    exact ⟨e.symm (⟨x,hx⟩,j),by simp [vertexList]⟩
  intro x hx y hy a b ha hb h
  change atPoint A _ j ∈ convexHull ℝ _
  rw [matrix_combo A j a b h]
  exact convex_convexHull ℝ _ hx hy ha hb h

end SwitchingUES.Supplement
