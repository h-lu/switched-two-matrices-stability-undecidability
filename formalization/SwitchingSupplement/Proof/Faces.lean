module

public import SwitchingSupplement.Proof.Halfspaces

/-! Zero sets of the tight inequalities and arbitrary unions of closed faces. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Faces


variable {p : ℕ} {P Z : Set (Point p)} {s t : Point p}
    {R : Type} [Field R] [Algebra R ℝ] {J : Finset (Aff p R)}

/-- Propagation along every segment on which the starting point is internal. -/
def Along (P Z : Set (Point p)) : Prop := Z ⊆ P ∧
  ∀ s ∈ Z, ∀ t ∈ P, ∀ d : ℝ, 0 < d → beyond s t d ∈ P → t ∈ Z

theorem along_of_faces (h : FaceUnion P Z) : Along P Z := by
  obtain ⟨F,hF,rfl⟩ := h
  constructor
  · rintro s ⟨Q,hQ,hs⟩
    exact (hF Q hQ).2.2.subset hs
  rintro s ⟨Q,hQ,hs⟩ t ht d hd hu
  exact ⟨Q,hQ,(hF Q hQ).2.2.left_mem_of_mem_openSegment ht hu hs (beyond_segment hd)⟩

theorem tight_segment (hJ : Describes P J) (hs : s ∈ P)
    (htight : ∀ f ∈ J, f.eval s = 0 → f.eval t = 0) :
    ∃ d : ℝ, 0 < d ∧ beyond s t d ∈ P := by
  have h : ∀ᶠ d in 𝓝 (0:ℝ), ∀ f ∈ (J : Set (Aff p R)), 0 ≤ f.eval (beyond s t d) := by
    apply (eventually_all_finite J.finite_toSet).mpr
    intro f hf
    have e (d : ℝ) : f.eval (beyond s t d) = (1+d)*f.eval s + -d*f.eval t :=
      f.combo _ _ (by ring) s t
    rcases ((hJ s).mp hs f hf).eq_or_lt with h0|h0
    · exact Eventually.of_forall fun d => by rw [e,h0.symm,htight f hf h0.symm]; simp
    have c : Continuous (fun d : ℝ => (1+d)*f.eval s + -d*f.eval t) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) <
      (1+(0:ℝ))*f.eval s + -(0:ℝ)*f.eval t by simpa using h0))] with d hd
    rw [e]
    exact le_of_lt hd
  obtain ⟨d,hd,hd'⟩ := ((h.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 _)).and
      self_mem_nhdsWithin).exists
  exact ⟨d,hd',(hJ _).mpr hd⟩

def negativeSum (I : Finset (Aff p R)) : Aff p R :=
  ⟨-(∑ f ∈ I, f.bias),fun i => -(∑ f ∈ I, f.slope i)⟩

theorem negative_eval (I : Finset (Aff p R)) (s : Point p) :
    (negativeSum I).eval s = -(∑ f ∈ I, f.eval s) := by
  simp only [Aff.eval,negativeSum,map_neg,map_sum,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := I)]
  ring

open Classical in
def tight (J : Finset (Aff p R)) (s : Point p) := J.filter (fun f => f.eval s = 0)

theorem tight_nonpos (hJ : Describes P J) (ht : t ∈ P) (s : Point p) :
    (negativeSum (tight J s)).eval t ≤ 0 := by
  rw [negative_eval,neg_nonpos]
  exact Finset.sum_nonneg fun f hf => (hJ t).mp ht f (Finset.filter_subset _ _ hf)

theorem tight_zero (hJ : Describes P J) (ht : t ∈ P) (s : Point p) :
    (negativeSum (tight J s)).eval t = 0 ↔ ∀ f ∈ J, f.eval s = 0 → f.eval t = 0 := by
  rw [negative_eval,neg_eq_zero,Finset.sum_eq_zero_iff_of_nonneg (s := tight J s)
    (fun f hf => (hJ t).mp ht f (Finset.filter_subset _ _ hf))]
  simp only [tight,Finset.mem_filter,and_imp]

def Exposing (P Z : Set (Point p)) (F : Finset (Aff p R)) : Prop :=
  F.Nonempty ∧ (∀ f ∈ F, ∀ s ∈ P, f.eval s ≤ 0) ∧
    ∀ s, s ∈ Z ↔ s ∈ P ∧ ∃ f ∈ F, f.eval s = 0

theorem expose (hJ : Describes P J) (hz : Along P Z) :
    ∃ F : Finset (Aff p R), Exposing P Z F := by
  classical
  let c : Aff p R := ⟨-1,fun _ => 0⟩
  have hc (s : Point p) : c.eval s = -1 := by simp [c,Aff.eval]
  have hfin : (tight J '' Z).Finite :=
    J.powerset.finite_toSet.subset (by
      rintro _ ⟨s,_,rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  obtain ⟨F,hF⟩ := ((hfin.image negativeSum).insert c).exists_finset_coe
  have mem (f : Aff p R) : f ∈ F ↔ f = c ∨ ∃ s ∈ Z, negativeSum (tight J s) = f := by
    rw [← Finset.mem_coe,hF,Set.mem_insert_iff,Set.image_image,Set.mem_image]
  refine ⟨F,⟨c,(mem c).mpr (.inl rfl)⟩,?_,?_⟩
  · intro f hf t ht
    rcases (mem f).mp hf with rfl|⟨s,_,rfl⟩
    · rw [hc]; norm_num
    exact tight_nonpos hJ ht s
  intro t
  constructor
  · intro ht
    exact ⟨hz.1 ht,_,(mem _).mpr (.inr ⟨t,ht,rfl⟩),
      (tight_zero hJ (hz.1 ht) t).mpr fun _ _ h => h⟩
  rintro ⟨ht,f,hf,e⟩
  rcases (mem f).mp hf with rfl|⟨s,hs,rfl⟩
  · rw [hc] at e; norm_num at e
  obtain ⟨d,hd,hu⟩ := tight_segment hJ (hz.1 hs) ((tight_zero hJ ht s).mp e)
  exact hz.2 s hs t ht d hd hu

theorem faces_of_along (hP : Polytope P) (h : Along P Z) : FaceUnion P Z := by
  obtain ⟨J,hJ⟩ := describe_real hP
  obtain ⟨F,_,nonpos,hF⟩ := expose hJ h
  let zero := fun f : Aff p ℝ => {s ∈ P | f.eval s = 0}
  refine ⟨zero '' (F : Set (Aff p ℝ)),?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    have c : Continuous f.eval := by unfold Aff.eval; fun_prop
    refine ⟨hP.2.1.isClosed.inter (isClosed_eq c continuous_const),?_,⟨fun _ hx => hx.1,?_⟩⟩
    · rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ a b ha hb he
      exact ⟨hP.convex hx hy ha hb he,by rw [f.combo a b he,ex,ey]; ring⟩
    rintro x hx y hy z ⟨_,ez⟩ ⟨a,b,ha,hb,he,rfl⟩
    rw [f.combo a b he] at ez
    refine ⟨hx,(nonpos f hf x hx).eq_or_lt.resolve_right ?_⟩
    intro hn
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hn)
      (mul_nonpos_of_nonneg_of_nonpos hb.le (nonpos f hf y hy))).ne ez
  ext s
  rw [hF]
  constructor
  · rintro ⟨hs,f,hf,he⟩
    exact ⟨zero f,⟨f,hf,rfl⟩,hs,he⟩
  rintro ⟨_,⟨f,hf,rfl⟩,hs,he⟩
  exact ⟨hs,f,hf,he⟩

end SwitchingUES.Supplement.Faces
