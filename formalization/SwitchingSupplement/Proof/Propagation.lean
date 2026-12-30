module

public import SwitchingSupplement.Proof.RankTransfer
public import SwitchingSupplement.Proof.Realize

/-! Propagation along a relative segment, then over the smallest face and the whole polytope. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


variable {p k m n : ℕ} {P : Set (Point p)} {A : Table p m n ℝ} {s t : Point p}

def mixed (A : Table p m n ℝ) (s t : Point p) (I : Finset (Fin m)) : Family m n :=
  fun i => if i ∈ I then atPoint A t i else atPoint A s i

theorem mixed_inside (hP : Polytope P) (e : VertexIndex P m k)
    (hs : s ∈ P) (ht : t ∈ P) (I : Finset (Fin m)) :
    Inside (mixed A s t I) (vertexList A e) := by
  intro i
  unfold mixed
  split
  · exact vertex_mem _ _ hP ht _
  exact vertex_mem _ _ hP hs _

theorem mixed_step (A : Table p m n ℝ) (s t : Point p) (I : Finset (Fin m))
    (i : Fin m) (hi : i ∉ I) :
    mixed A s t (insert i I) =
      alter (mixed A s t I) i (atPoint A t i - atPoint A s i) := by
  funext j
  by_cases e : j = i
  · simp [alter,mixed,e,hi]
  simp [alter,mixed,e]

variable [NeZero m] [NeZero n] [NeZero k]

theorem along (hP : Polytope P) (hA : RankOneOn P A) (e : VertexIndex P m k)
    (hs : s ∈ P) (ht : t ∈ P) (hg : growth (atPoint A s) = growth (vertexList A e))
    {d : ℝ} (hd : 0 < d) (hu : beyond s t d ∈ P) :
    growth (atPoint A t) = growth (vertexList A e) := by
  have h (I : Finset (Fin m)) : growth (mixed A s t I) = growth (vertexList A e) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [show mixed A s t ∅ = atPoint A s by funext i; simp [mixed]]
      exact hg
    | @insert i I hi ih =>
      rw [mixed_step A s t I i hi]
      apply replace_mode (mixed_inside hP e hs ht I) ih (hA i t ht s hs) hd
      rw [show mixed A s t I i = atPoint A s i from ite_eq_right hi]
      refine ⟨by rw [add_sub_cancel]; exact vertex_mem _ _ hP ht _,?_⟩
      have he : atPoint A (beyond s t d) i =
          atPoint A s i + (-d) • (atPoint A t i - atPoint A s i) := by
        rw [beyond,matrix_combo _ _ _ _ (by ring),add_smul,one_smul,smul_sub,neg_smul,neg_smul]
        abel
      rw [← he]
      exact vertex_mem _ _ hP hu _
  rw [← h Finset.univ]
  congr 1
  funext i
  simp [mixed]

theorem propagate_enum (hP : Polytope P) (hA : RankOneOn P A)
    (e : VertexIndex P m k) : Propagation P A := by
  let V := vertexList A e
  have mono (s : Point p) (hs : s ∈ P) : growth (atPoint A s) ≤ growth V :=
    Inside.growth (show Inside (atPoint A s) V from vertex_mem A e hP hs)
  refine ⟨k,NeZero.pos _,e,growth V,fun s => growth (atPoint A s),
    has_growth _,fun _ _ => has_growth _,?_,?_⟩
  · rintro ⟨s,hs,hg⟩ t ht
    obtain ⟨_,hd,hu⟩ := interior_extension hs ht
    exact along hP hA e (intrinsicInterior_subset hs) ht hg hd hu
  intro hv
  apply Faces.faces_of_along hP
  refine ⟨fun _ h => h.1,?_⟩
  rintro s ⟨hs,hg⟩ t ht d hd hu
  have e0 : growth V = 0 := le_antisymm hv (hg ▸ mono s hs)
  exact ⟨ht,(along hP hA e hs ht (hg.trans e0.symm) hd hu).trans e0⟩

omit [NeZero m] [NeZero n] in
theorem propagate (hP : Polytope P) (hm : 0 < m) (hn : 0 < n) (hA : RankOneOn P A) :
    Propagation P A := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k,hk,⟨e⟩⟩ := hP.index hm
  let : NeZero k := ⟨hk.ne'⟩
  exact propagate_enum hP hA e

end SwitchingUES.Supplement.Rank
