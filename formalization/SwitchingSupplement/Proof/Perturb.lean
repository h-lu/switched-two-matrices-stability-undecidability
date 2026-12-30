module

public import SwitchingSupplement.Proof.Cone
public import SwitchingSupplement.Proof.Scaling

/-! Correction by the rational right inverse enforces the exact quotient identity. Openness on the compact cube gives a rational common perturbation. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Pencils
variable {n l p : ℕ} {k : Fin n}

def castM (M : Rect n l ℚ) : Rect n l ℝ := M.map Rat.cast
def castF (M : Fin 2 → Mat l ℚ) : Family 2 l := fun j => castM (M j)

theorem RatEntries.cast {P : Rect n l ℝ} (h : RatEntries P) : ∃ M, P = castM M := by
  choose q e using h
  exact ⟨Matrix.of q,Matrix.ext e⟩

theorem dense_pair (l : ℕ) : DenseRange (@castF l) := by
  let f (a : Fin l → Fin l → ℚ) (i j : Fin l) := (a i j : ℝ)
  have d : DenseRange f := DenseRange.piMap (X := fun _ => RationalPoint l)
    (Y := fun _ => State l) (f := fun _ => toReal) fun _ => dense
  have h : DenseRange (Matrix.of (m := Fin l) (n := Fin l) (α := ℝ)) :=
    Matrix.of.surjective.denseRange
  have c : Continuous (Matrix.of (m := Fin l) (n := Fin l) (α := ℝ)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have b : DenseRange (@castM l l) := h.comp d c
  exact DenseRange.piMap (X := fun _ => Mat l ℚ) (Y := fun _ => Mat l ℝ)
    (f := fun _ => castM) fun _ => b

variable (P : Rect n l ℝ) (R : Rect l n ℝ) (Q : Family 2 l)

def adjust (A : Family 2 n) : Family 2 l :=
  fun j => Q j + R * (A j * P - P * Q j)

theorem quotient (e : P * R = 1) (A : Family 2 n) (j) :
    P * adjust P R Q A j = A j * P := by
  rw [adjust,Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.one_mul,add_sub_cancel]

theorem rank (A B : Family 2 n) (h : (A 1 - B 1).rank ≤ 1) :
    (adjust P R Q A 1 - adjust P R Q B 1).rank ≤ 1 := by
  rw [adjust,adjust,add_sub_add_left_eq_sub,← Matrix.mul_sub,sub_sub_sub_cancel_right,
    ← Matrix.sub_mul]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans h)

theorem openness {X : Type} [TopologicalSpace X] {x : X} {F : X → Point p → Family 2 l}
    (c : ∀ j, Continuous fun z : X × Point p => F z.1 z.2 j)
    (a : ∀ s ∈ cube p, StrictMetzler (F x s)) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ cube p, StrictMetzler (F y s) := by
  apply (isCompact_Icc (a := (0:Point p)) (b := 1)).eventually_forall_of_forall_eventually
  intro s hs
  unfold StrictMetzler
  simp only [Filter.eventually_all]
  intro j i u ne
  exact (((c j).matrix_elem i u).continuousAt (x := (x,s))).eventually
    (lt_mem_nhds (a s hs j i u ne))

variable {H : ℚ → Point p → Family 2 n}

theorem positive_scale (a : ∀ s, H 0 s = H 0 0) (b : StrictMetzler Q)
    (e : ∀ j, P * Q j = H 0 0 j * P)
    (c : ∀ j, Continuous fun z : ℚ × Point p => H z.1 z.2 j) :
    ∃ ξ ∈ Ioc (0:ℚ) 1, ∃ B : Fin 2 → Mat l ℚ, ∀ s ∈ cube p,
      StrictMetzler (adjust P R (castF B) (H ξ s)) := by
  have h : ∀ᶠ ξ in 𝓝 (0:ℚ), ∀ s ∈ cube p, StrictMetzler (adjust P R Q (H ξ s)) := by
    apply openness (F := fun r s => adjust P R Q (H r s))
    · intro j
      exact continuous_const.add (continuous_const.matrix_mul
        (((c j).matrix_mul continuous_const).sub continuous_const))
    intro s _
    have g : adjust P R Q (H 0 s) = Q := by
      funext j
      rw [adjust,a,e,sub_self,Matrix.mul_zero,add_zero]
    rwa [g]
  obtain ⟨ξ,u,v⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioc_mem_nhdsGT (show (0:ℚ) < 1 by norm_num))).exists
  have y : ∀ᶠ M in 𝓝 Q, ∀ s ∈ cube p, StrictMetzler (adjust P R M (H ξ s)) := by
    apply openness (F := fun M s => adjust P R M (H ξ s)) _ u
    intro j
    have r : Continuous fun z : Family 2 l × Point p => z.1 j :=
      (continuous_apply _).comp continuous_fst
    have g : Continuous fun z : Family 2 l × Point p => H ξ z.2 j :=
      (c j).comp (continuous_const.prodMk continuous_snd)
    exact r.add (continuous_const.matrix_mul ((g.matrix_mul continuous_const).sub
      (continuous_const.matrix_mul r)))
  obtain ⟨W,w,o,z⟩ := mem_nhds_iff.mp y
  obtain ⟨M,m⟩ := (dense_pair l).exists_mem_open o ⟨_,z⟩
  exact ⟨ξ,v,M,w m⟩

structure Suitable (k : Fin n) (H : ℚ → Point p → Family 2 n)
    (ξ : ℚ) (P : Rect n l ℚ) (R : Rect l n ℚ) (Q : Fin 2 → Mat l ℚ) : Prop where
  scale : ξ ∈ Ioc (0:ℚ) 1
  row : ∀ j, castM P k j = 1
  inverse : castM P * castM R = 1
  strict : ∀ s ∈ cube p, StrictMetzler (adjust (castM P) (castM R) (castF Q) (H ξ s))

theorem has_lift [NeZero n] (a : ∀ s, H 0 s = H 0 0) (h : Splits k (H 0 0))
    (c : ∀ j, Continuous fun z : ℚ × Point p => H z.1 z.2 j) :
    ∃ (l : ℕ) (_ : 0 < l) (ξ : ℚ) (P : Rect n l ℚ) (R : Rect l n ℚ) (Q : Fin 2 → Mat l ℚ),
      Suitable k H ξ P R Q := by
  obtain ⟨m,u,Q,V,B,g,w,f⟩ := at_limit h
  obtain ⟨p,rfl⟩ := g.proj.cast
  obtain ⟨r,rfl⟩ := g.right.cast
  obtain ⟨ξ,v,b,z⟩ := positive_scale _ (castM r) _ a w f c
  exact ⟨m,u,ξ,p,r,b,⟨v,g.row,g.inverse,z⟩⟩

end SwitchingUES.Supplement.Positive
