module

public import SwitchingSupplement.Proof.Slabs

/-! Transport of all three fixed-parameter versions under rational slab restriction. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


variable {p d : ℕ}

theorem Aff.rescale_eval (f : Aff (d+1) ℚ) (e : ℕ) (s : Point (d+1)) :
    (f.rescale e).eval s = f.eval (slab e s) := by
  simp only [Aff.eval,Fin.sum_univ_succ,Aff.rescale,slab,ite_true,Fin.succ_ne_zero,ite_false,
    eq_ratCast,Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  ring

def Pair.toTable (P : Pair p) : Table p 2 P.order ℚ :=
  fun j => if j = 0 then P.first.map (fun q => ⟨q,0⟩) else P.second

theorem Pair.table_eval (P : Pair p) (s : Point p) : atPoint P.toTable s = P.eval s := by
  funext i
  by_cases h : i = 0
  · apply Matrix.ext
    intro j k
    simp only [atPoint,toTable,h,ite_true,Pair.eval,Matrix.map_apply]
    simp [Aff.eval]
  simp only [atPoint,toTable,h,ite_false,Pair.eval]

theorem Pair.rescale_eval (P : Pair (d+1)) (e : ℕ) (s : Point (d+1)) :
    (P.rescale e).eval s = P.eval (slab e s) := by
  funext i
  by_cases h : i = 0
  · simp only [eval,h,ite_true,rescale]
  simp only [eval,h,ite_false,rescale,Matrix.map_map,Function.comp_def,Aff.rescale_eval]

theorem Pair.varies_iff (P : Pair p) (i j : Fin P.order) :
    Varies P i j ↔ ∃ k, (P.second i j).slope k ≠ 0 := by
  have e (s : Point p) : P.eval s 1 i j = (P.second i j).eval s := by
    simp only [Pair.eval,one_ne_zero,ite_false,Matrix.map_apply]
  simp only [Varies,e]
  constructor
  · rintro ⟨s,_,t,_,h⟩
    by_contra! hz
    exact h (by simp [Aff.eval,hz])
  rintro ⟨k,hk⟩
  let x : Point p := fun l => if l = k then 1 else 0
  have hx : x ∈ cube p := by
    constructor <;> intro i <;> simp [x] <;> split <;> simp
  refine ⟨x,hx,0,⟨le_rfl,fun _ => zero_le_one⟩,?_⟩
  simpa [Aff.eval,x] using hk

theorem Pair.rescale_varies (P : Pair (d+1)) (e : ℕ) (i j : Fin P.order) :
    Varies (P.rescale e) i j ↔ Varies P i j := by
  refine ((P.rescale e).varies_iff i j).trans (Iff.trans ?_ (P.varies_iff i j).symm)
  have hp : right e - left e ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast
    (Slabs.bounds e).2.1))
  refine exists_congr fun k => ?_
  change (Aff.rescale (P.second i j) e).slope k ≠ 0 ↔ _
  by_cases hk : k = 0 <;> simp [hk,Aff.rescale,hp]

variable {P : Pair (d+1)}

theorem Realizes.rescale (h : Realizes P (universalClosed d)) (e : ℕ) :
    Realizes (P.rescale e) (closedAt (d+1) e) := by
  obtain ⟨he,⟨C,hC,hb⟩,⟨δ,hδ,hu⟩,hp⟩ := h
  refine ⟨?_,⟨C,hC,?_⟩,⟨δ,hδ,?_⟩,?_⟩
  · intro s hs
    rw [P.rescale_eval,← Slabs.restriction (e := e) hs]
    exact he _ (Slabs.into e hs)
  · intro s hs
    rw [P.rescale_eval]
    exact hb _ (Slabs.into e hs)
  · intro s hs
    rw [P.rescale_eval]
    exact hu _ (Slabs.into e hs)
  intro s hs
  rw [P.rescale_eval]
  exact hp _ (Slabs.into e hs)

theorem OneColumn.rescale (h : OneColumn P) (e : ℕ) : OneColumn (P.rescale e) := by
  obtain ⟨⟨j,rows,he⟩,hs⟩ := h
  refine ⟨⟨j,rows,fun i k => (P.rescale_varies e i k).trans (he i k)⟩,?_⟩
  intro s h
  rw [P.rescale_eval]
  exact hs _ (Slabs.into e h)

theorem FixedProjection.rescale (h : FixedProjection P) (e : ℕ) :
    FixedProjection (P.rescale e) := by
  obtain ⟨⟨D,ht,hd,he⟩,hr,hp⟩ := h
  refine ⟨⟨D,ht,hd,?_⟩,?_,?_⟩
  · intro s hs
    rw [P.rescale_eval]
    exact he _ (Slabs.into e hs)
  · intro s hs t ht
    rw [P.rescale_eval,P.rescale_eval]
    exact hr _ (Slabs.into e hs) _ (Slabs.into e ht)
  intro s hs
  rw [P.rescale_eval]
  exact hp _ (Slabs.into e hs)

theorem PositivePair.rescale (h : PositivePair P) (e : ℕ) : PositivePair (P.rescale e) := by
  constructor
  · intro s hs
    rw [P.rescale_eval]
    exact h.1 _ (Slabs.into e hs)
  intro s hs t ht
  rw [P.rescale_eval,P.rescale_eval]
  exact h.2 _ (Slabs.into e hs) _ (Slabs.into e ht)

end SwitchingUES.Supplement
