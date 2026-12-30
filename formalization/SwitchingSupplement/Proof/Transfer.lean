module

public import SwitchingSupplement.Proof.Intertwine

/-! Transfer of the zero set, uniform interval bounds, periodic decay and the common Hurwitz margin through the quotient. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


variable {p : ℕ} {M H : Pair p} {K : Set (Point p)}
  {P : Rect H.order M.order ℝ} {R : Rect M.order H.order ℝ} {k : Fin H.order}

theorem transfer (h : Realizes H K)
    (w : ∀ s ∈ cube p, StrictMetzler (M.eval s))
    (row : ∀ j, P k j = 1) (r : P * R = 1)
    (a : ∀ s, ∀ j, P * M.eval s j = H.eval s j * P) : Realizes M K := by
  let : NeZero H.order := ⟨H.positive.ne'⟩
  let : NeZero M.order := ⟨M.positive.ne'⟩
  apply realize_of_bounds
  · intro s hs
    obtain ⟨x,_,le,e,u⟩ := h.1 s hs
    rw [ues row (w s hs) r (a s),u,not_lt,← e]
    exact ⟨le_antisymm le,Eq.ge⟩
  · obtain ⟨C,hC,g⟩ := h.2.1
    refine ⟨factor P*C,mul_pos factor_pos hC,fun s hs B hb t ht => ?_⟩
    have b := shift_hull hb ht
    obtain ⟨D,d,y,_⟩ := select_hull (a s) b
    obtain ⟨Φ,f,z⟩ := g _ hs D d 0 le_rfl
    simp only [add_zero] at f
    refine ⟨_,(hull_cap b).transition,fun t' ht' => ?_⟩
    have b' := z t' ht'
    rw [(hull_cap d).flow_eq f ht'] at b'
    exact (transfer_bound row (w _ hs) b d y ht').trans (mul_le_mul_of_nonneg_left b' factor_pos.le)
  intro s hs B hb hp
  obtain ⟨D,d,g,t⟩ := select_hull (a s) hb
  obtain ⟨C,η,hC,hη,u⟩ := h.2.2.2 _ hs _ d (t hp)
  exact ⟨_,_,mul_pos factor_pos hC,hη,transfer_decay row (w s hs) hb d g u⟩

end SwitchingUES.Supplement.Positive
