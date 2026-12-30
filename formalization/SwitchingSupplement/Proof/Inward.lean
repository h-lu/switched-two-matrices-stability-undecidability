module

public import SwitchingSupplement.Proof.Exposed
public import SwitchingUES.Proof.Grid

/-! One Euler step of each stable mode maps a whole gauge ball strictly inside a smaller ball. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open PolyLyap
variable {n : ℕ} {g : Gauge n} {A : Family 2 n} {a : ℝ}

def ball (g : Gauge n) (r : ℝ) := {x | g.val x ≤ r}

theorem compact_ball [NeZero n] (g : Gauge n) (r : ℝ) : IsCompact (ball g r) := by
  refine (isCompact_closedBall (0 : State n) r).of_isClosed_subset
    (isClosed_le g.cont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (g.lower x).trans hx

abbrev Quadruple (n : ℕ) := Fin 2 × State n × State n

def inner (y : Quadruple n) := y.2.1 ⬝ᵥ y.2.2

def velocity (A : Family 2 n) (y : Quadruple n) :=
  y.2.1 ⬝ᵥ (A y.1).mulVec y.2.2

theorem inward_step [NeZero n] (a0 : 0 < a) (h : Contracts g A a) :
    ∃ t : ℝ, 0 < t ∧ ∀ i x, g.val x ≤ 1 → g.val ((step t (A i)).mulVec x) < 1 := by
  let T : Set (Quadruple n) := univ ×ˢ g.rows ×ˢ ball g 1
  have cp : IsCompact T := isCompact_univ.prod (g.compact.prod (compact_ball _ _))
  have p : Continuous (inner (n := n)) :=
    (continuous_fst.comp continuous_snd).dotProduct (continuous_snd.comp continuous_snd)
  have q : Continuous (velocity A) :=
    (continuous_fst.comp continuous_snd).dotProduct
      (((continuous_of_discreteTopology (f := A)).comp continuous_fst).matrix_mulVec
        (continuous_snd.comp continuous_snd))
  let ok (t : ℝ) (y : Quadruple n) :=
    |inner y + t * velocity A y| < 1 ∨ 2*inner y*velocity A y + t * (velocity A y)^2 < 0
  have o : IsOpen {z : ℝ × Quadruple n | ok z.1 z.2} :=
    (isOpen_lt ((p.comp continuous_snd).add (continuous_fst.mul (q.comp continuous_snd))).abs
      continuous_const).union (isOpen_lt
        (((continuous_const.mul (p.comp continuous_snd)).mul (q.comp continuous_snd)).add
          (continuous_fst.mul ((q.comp continuous_snd).pow 2))) continuous_const)
  have r : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ T, ok t y := by
    apply cp.eventually_forall_of_forall_eventually
    rintro ⟨i,u,x⟩ ⟨_,hu,hx⟩
    apply o.eventually_mem
    change g.val x ≤ 1 at hx
    simp only [Set.mem_ofPred_eq,ok,inner,velocity,zero_mul,add_zero]
    rcases ((g.le hu x).trans hx).eq_or_lt with e|e
    · have w := exposed h hu (show x ∈ g.unit from le_antisymm hx (e.ge.trans (g.le hu x))) e i
      unfold changeRate at w
      right; linarith
    exact .inl e
  obtain ⟨t,ht,ht'⟩ := ((r.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  change 0 < t at ht'
  refine ⟨t,ht',fun i x hx => ?_⟩
  obtain ⟨u,hu,e⟩ := g.attains ((step t (A i)).mulVec x)
  rw [← e,step,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  rcases ht (i,u,x) ⟨trivial,hu,hx⟩ with k|k
  · exact k
  rw [← sq_lt_one_iff_abs_lt_one]
  have le := pow_le_pow_left₀ (abs_nonneg _) ((g.le hu x).trans hx) 2
  rw [sq_abs,one_pow] at le
  change 2 * (u ⬝ᵥ x) * (u ⬝ᵥ (A i).mulVec x) + t * (u ⬝ᵥ (A i).mulVec x)^2 < 0 at k
  linarith [mul_neg_of_pos_of_neg ht' k]

theorem contracted_max [NeZero n] (M : Family 2 n)
    (q : ∀ i x, g.val x ≤ 1 → g.val ((M i).mulVec x) < 1) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ i x, g.val x ≤ 1 → g.val ((M i).mulVec x) ≤ r := by
  have u (i : Fin 2) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ x, g.val x ≤ 1 → g.val ((M i).mulVec x) ≤ r := by
    have c : Continuous fun x : State n => g.val ((M i).mulVec x) :=
      g.cont.comp ((continuous_const (y := M i)).matrix_mulVec continuous_id)
    obtain ⟨x,hx,a⟩ := (compact_ball g 1).exists_isMaxOn
      ⟨0,show g.val 0 ≤ 1 by simp⟩ c.continuousOn
    exact ⟨_,g.nonneg _,q i x hx,fun _ h => a h⟩
  obtain ⟨r,hr,br,t⟩ := u 0
  obtain ⟨w,hw,bw,v⟩ := u 1
  refine ⟨max r w,le_max_of_le_left hr,max_lt br bw,fun i x hx => ?_⟩
  fin_cases i
  · exact le_max_of_le_left (t x hx)
  exact le_max_of_le_right (v x hx)

theorem inward [NeZero n] (h : UES A) :
    ∃ (g : Gauge n) (t r : ℝ), 0 < t ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ i x, g.val x ≤ 1 → g.val ((step t (A i)).mulVec x) ≤ r := by
  obtain ⟨g,a,a0,b⟩ := contracting h
  obtain ⟨t,ht,q⟩ := inward_step a0 b
  obtain ⟨r,r0,r1,v⟩ := contracted_max (g := g) (fun i => step t (A i)) q
  exact ⟨g,t,r,ht,r0,r1,v⟩

end SwitchingUES.Supplement.Positive
