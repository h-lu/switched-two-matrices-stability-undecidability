module

public import SwitchingUES.Proof.Damp

/-! The damped matrix pencil realizes exactly the free motions with zero output. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

open Scheme
namespace Core
variable (G : Core I D) {s : ℝ} {v : Law}

def damage (s : ℝ) (z : State (Fintype.card (I ⊕ D))) :=
  G.loss s (z ∘ num (I ⊕ D))

theorem dissipation (hs : s ∈ Icc (0:ℝ) 1) :
    (G.scheme.line.quad s hs).Dissipates (G.scheme.line.pair s) (G.damage s) := by
  refine ⟨?_,fun _ => G.loss_nonneg hs _,?_⟩
  · unfold damage loss
    exact continuous_finsetSum _ (fun _ _ => continuous_const.mul ((continuous_apply _).pow 2))
  intro j x
  have h (v : ℝ) :
      (G.scheme.line.quad s hs).dot x ((G.scheme.blend s v).mulVec x) = -G.damage s x := by
    change (∑ i, G.scheme.line.weight s i * x i * (G.scheme.blend s v).mulVec x i) = _
    rw [← (num (I ⊕ D)).sum_comp]
    simp only [G.scheme.weight,G.scheme.action]
    exact G.identity s hs v _
  fin_cases j
  · simpa [blend] using h 0
  · simpa [blend,show (2:ℝ)*(1/2)=1 by norm_num] using h (1/2)

def Free (s : ℝ) (v : Law) :=
  ∃ x, Motion (G.free.act s) v x ∧ x 0 ≠ 0 ∧
    ∀ t, 0 ≤ t → ∀ d, G.C d (x t) = 0

theorem reveal (hs : s ∈ Icc (0:ℝ) 1) {z : ℝ → Vec (I ⊕ D)}
    (h : Motion (G.scheme.act s) v z) (hn : z 0 ≠ 0)
    (hz : ∀ t, 0 ≤ t → G.loss s (z t) = 0) : G.Free s v := by
  let x (t : ℝ) := z t ∘ Sum.inl
  have hd (t : ℝ) (ht : 0 ≤ t) := (G.loss_eq_zero hs _).mp (hz t ht)
  have hc : Regular x := fun i => h.ac (Sum.inl i)
  refine ⟨x,⟨hc,?_⟩,?_,?_⟩
  · filter_upwards [h.der,ae_time_ge] with t ht ht₀
    intro i
    have hi := ht (Sum.inl i)
    rw [G.left,hd t ht₀,G.adj_zero,sub_zero] at hi
    exact hi
  · intro h0
    apply hn
    funext i
    rcases i with i|i
    · exact congrFun h0 i
    · exact congrFun (hd 0 le_rfl) i
  · intro t ht d
    have hzero (r : ℝ) (hr : 0 ≤ r) : z r (.inr d) = 0 := congrFun (hd r hr) d
    apply everywhere (f := fun r => G.C d (x r)) (g := fun _ => 0)
      _ (fun _ _ => continuousOn_const) _ ht
    · intro T hT
      simpa only [uIcc_of_le hT.le] using ((G.rational d).ac hc T hT.le).continuousOn
    · filter_upwards [h.der,ae_time_pos] with r hr hp
      have hder := hr (Sum.inr d)
      rw [G.right, hzero r hp.le, sub_zero] at hder
      apply hder.unique
      apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with t ht using hzero t ht.le

theorem lift {x : ℝ → Vec I} (h : Motion (G.free.act s) v x)
    (hc : ∀ t, 0 ≤ t → ∀ d, G.C d (x t) = 0) :
    Motion (G.scheme.act s) v (fun t => Sum.elim (x t) (0 : Vec D)) := by
  constructor
  · rintro (i|d)
    · exact h.ac _
    · exact AC.zero
  · filter_upwards [h.der,ae_time_ge] with t ht ht₀
    rintro (i|d)
    · rw [G.left, show (Sum.elim (x t) (0 : Vec D) ∘ Sum.inr) = 0 from rfl,G.adj_zero,sub_zero]
      exact ht i
    · rw [G.right,show (Sum.elim (x t) (0 : Vec D) ∘ Sum.inl) = x t from rfl, hc t ht₀]
      simpa using hasDerivAt_const t (0:ℝ)

theorem decode (hs : s ∈ Icc (0:ℝ) 1)
    {B : ℝ → Mat (Fintype.card (I ⊕ D)) ℝ}
    (he : B =ᵐ[time] G.scheme.blend s ∘ v)
    (h : G.scheme.line.undamped (G.damage s) B) : G.Free s v := by
  obtain ⟨z,hz,hn,h0⟩ := h
  refine G.reveal hs (G.scheme.to_motion hz he) ?_ h0
  intro e
  apply hn
  funext i
  obtain ⟨j,rfl⟩ := (num (I ⊕ D)).surjective i
  exact congrFun e j

theorem encode (h : G.Free s v) :
    G.scheme.line.undamped (G.damage s) (G.scheme.blend s ∘ v) := by
  obtain ⟨x,h,hn,hc⟩ := h
  let z (t : ℝ) := Sum.elim (x t) (0 : Vec D)
  refine ⟨pack z,G.scheme.to_solves (G.lift h hc) EventuallyEq.rfl,?_,?_⟩
  · intro e
    apply hn
    funext i
    have hi := congrFun e (num _ (Sum.inl i))
    simpa [pack,z] using hi
  · intro t _
    apply Finset.sum_eq_zero
    intro d _
    simp [pack,z]

end Core
end SwitchingUES.Pencils
