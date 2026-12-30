module

public import SwitchingSupplement.Proof.Gauge

/-! Uniform negativity near the exposed supporting rows, and finite subcovers. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open Matrix Real

variable {n m : ℕ} {g : Gauge n} {A : Family m n} {a : ℝ}

def changeRate (u x : State n) (M : Mat n ℝ) := (u ⬝ᵥ x) * (u ⬝ᵥ M.mulVec x)

theorem exposed (h : Contracts g A a) {u x : State n} (hu : u ∈ g.rows)
    (hx : x ∈ g.unit) (e : |u ⬝ᵥ x| = 1) (i : Fin m) :
    changeRate u x (A i) ≤ -a := by
  let Y := fun t => (Single.expAt (A i) t).mulVec x
  have d := (Rank.d_dot u (mv_derivative x (Single.d_expAt (A i) 0))).fun_pow 2
  have l := d.fun_sub ((((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp).fun_pow 2)
  have eq : (u ⬝ᵥ x)^2 = 1 := by rw [← sq_abs,e,one_pow]
  have cmp (t : ℝ) (ht : 0 ≤ t) :
      (u ⬝ᵥ Y t)^2 - exp (-a*t)^2 ≤ (u ⬝ᵥ Y 0)^2 - exp (-a*0)^2 := by
    have hm := (g.le hu (Y t)).trans (h i t ht x)
    rw [show g.val x = 1 from hx,mul_one] at hm
    have z : Y 0 = x := by simp [Y]
    rw [z,eq,mul_zero,exp_zero,one_pow,sub_self,sub_nonpos,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hm _
  have b := Rank.right_deriv_le l cmp
  simp only [Single.expAt_zero,Matrix.one_mulVec,mul_one,mul_zero,exp_zero,one_mul,
    Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] at b
  unfold changeRate
  linarith

def domain (g : Gauge n) (m : ℕ) : Set (Fin m × State n × State n) := univ ×ˢ g.rows ×ˢ g.unit
def rate (A : Family m n) (z : Fin m × State n × State n) :=
  changeRate z.2.1 z.2.2 (A z.1)

theorem continuous_rate (A : Family m n) : Continuous (rate A) := by
  have h := (continuous_of_discreteTopology (f := A)).comp
    (continuous_fst (Y := State n × State n))
  exact ((continuous_fst.comp continuous_snd).dotProduct
    (continuous_snd.comp continuous_snd)).mul ((continuous_fst.comp continuous_snd).dotProduct
      (h.matrix_mulVec (continuous_snd.comp continuous_snd)))

theorem near_exposed [NeZero n] (h : Contracts g A a) (ha : 0 < a) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ u ∈ g.rows, ∀ x ∈ g.unit, ∀ i, changeRate u x (A i) ≤ B ∧
        (α ≤ |u ⬝ᵥ x| → changeRate u x (A i) ≤ -(a/2)) := by
  let D := domain g m
  let c := fun z : Fin m × State n × State n => |z.2.1 ⬝ᵥ z.2.2|
  have hc : Continuous c :=
    ((continuous_fst.comp continuous_snd).dotProduct (continuous_snd.comp continuous_snd)).abs
  have cp : IsCompact D := isCompact_univ.prod (g.compact.prod g.unit_compact)
  obtain ⟨R,hR⟩ := cp.exists_bound_of_continuousOn (continuous_rate A).continuousOn
  let bad := D ∩ {z | -(a/2) ≤ rate A z}
  have aux : ∃ α, 0 < α ∧ α < 1 ∧ ∀ z ∈ bad, c z < α := by
    by_cases b : bad.Nonempty
    · obtain ⟨z,hz,hm⟩ := (cp.inter_right (isClosed_le continuous_const
        (continuous_rate A))).exists_isMaxOn b hc.continuousOn
      obtain ⟨⟨_,hu,hx⟩,hr⟩ := hz
      have e : c z < 1 := by
        apply ((g.le hu z.2.2).trans_eq (show g.val z.2.2 = 1 from hx)).lt_of_ne
        intro he
        have l := exposed h hu hx he z.1
        have r : -(a/2) ≤ changeRate z.2.1 z.2.2 (A z.1) := hr
        linarith
      obtain ⟨α,ea,ah⟩ := exists_between e
      exact ⟨α,(abs_nonneg _).trans_lt ea,ah,fun _ hw => (hm hw).trans_lt ea⟩
    exact ⟨1/2,by norm_num,by norm_num,fun z hz => (b ⟨z,hz⟩).elim⟩
  obtain ⟨α,ha,hb,hα⟩ := aux
  refine ⟨α,max 1 R,ha,hb,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro u hu x hx i
  have hd : (i,u,x) ∈ D := ⟨trivial,hu,hx⟩
  refine ⟨(le_abs_self _).trans ((hR _ hd).trans (le_max_right _ _)),?_⟩
  intro hl
  exact le_of_not_gt fun ht => hl.not_gt (hα _ ⟨hd,ht.le⟩)

theorem cover [NeZero n] (g : Gauge n) {β : ℝ} (hb : β < 1) :
    ∃ F : Finset (State n), (∀ u ∈ F, u ∈ g.rows) ∧
      ∀ x ∈ g.unit, ∃ u ∈ F, β < |u ⬝ᵥ x| := by
  let c := fun u : State n => {x | β < |u ⬝ᵥ x|}
  have h (u : State n) : IsOpen (c u) :=
    isOpen_lt continuous_const (continuous_const.dotProduct continuous_id).abs
  have s : g.unit ⊆ ⋃ u ∈ g.rows, c u := by
    intro x hx
    obtain ⟨u,hu,e⟩ := g.attains x
    exact mem_iUnion₂.mpr ⟨u,hu,show β < |u ⬝ᵥ x| from hb.trans_eq
      ((show g.val x = 1 from hx).symm.trans e.symm)⟩
  obtain ⟨F,hF,hf,e⟩ := g.unit_compact.elim_finite_subcover_image (fun i _ => h i) s
  refine ⟨hf.toFinset,fun u hu => hF (hf.mem_toFinset.mp hu),?_⟩
  intro x hx
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (e hx)
  exact ⟨u,hf.mem_toFinset.mpr hu,h⟩

end SwitchingUES.Supplement.PolyLyap
