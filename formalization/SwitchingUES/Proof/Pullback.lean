module

public import SwitchingUES.Proof.CompactMoments

/-! Continuity of the transformed constraints in the matrix entries, with no topology required on the polynomial ring. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}

open Filter
open scoped Topology

variable {A : Ideal (RingOf I)} {h : I} {σ : I → ℂ} {L : Moment I}

variable [Fintype I]

abbrev MotionMatrix (I : Type) := ℝ → Matrix I I ℝ

def change (U : Matrix I I ℝ) : RingOf I →ₐ[ℂ] RingOf I :=
  aeval (fun i => ∑ j, C (U i j : ℂ) * X j)

theorem change_X (U : Matrix I I ℝ) (i : I) :
    change U (X i) = ∑ j, C (U i j : ℂ) * X j := aeval_X _ _

theorem change_C (U : Matrix I I ℝ) (c : ℂ) : change U (C c) = C c := by
  rw [change,aeval_C,algebraMap_eq]

def translate (U : Matrix I I ℝ) (x : I → ℂ) (i : I) :=
  ∑ j, (U i j : ℂ) * x j

theorem eval_change (U : Matrix I I ℝ) (x : I → ℂ) (p : RingOf I) :
    eval x (change U p) = eval (translate U x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [change_C,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,change_X,eval_X,map_sum,eval_C,translate]

private theorem distribute (U : Matrix I I ℝ) (L : Moment I) (p q : RingOf I) (i : I) :
    L (q * change U (p * X i)) =
      ∑ j, (U i j : ℂ) * L ((q * X j) * change U p) := by
  rw [map_mul (change U),change_X,Finset.mul_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show q * (change U p * (C (U i j : ℂ) * X j)) =
    C (U i j : ℂ) * ((q * X j) * change U p) by ring,C_mul',map_smul,smul_eq_mul]

theorem change_limit {f : ℕ → Moment I} {U : Matrix I I ℝ} {V : ℕ → Matrix I I ℝ}
    (hl : ∀ p, Tendsto (fun i => f i p) tailFilter (𝓝 (L p)))
    (hU : ∀ i j, Tendsto (fun k => V k i j) tailFilter (𝓝 (U i j))) (p q : RingOf I) :
    Tendsto (fun k => f k (q * change (V k) p)) tailFilter (𝓝 (L (q * change U p))) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => simp only [change_C]; exact hl _
  | add p r hp hr =>
    simp only [map_add,mul_add]
    exact (hp q).add (hr q)
  | mul_X p i hp =>
    simp only [distribute]
    exact tendsto_finsetSum _ fun j _ => (hU i j).ofReal.mul (hp _)

def pulled (G : Set (RingOf I)) (U : MotionMatrix I) : Ideal (RingOf I) :=
  Ideal.span {p | ∃ t : ℝ, 0 ≤ t ∧ ∃ q ∈ G, p = change (U t) q}

def Approaches (V : ℕ → MotionMatrix I) (U : MotionMatrix I) :=
  ∀ t, 0 ≤ t → ∀ i j, Tendsto (fun k => V k t i j) tailFilter (𝓝 (U t i j))

theorem kills_limit {G : Set (RingOf I)} {f : ℕ → Moment I}
    {U : MotionMatrix I} {V : ℕ → MotionMatrix I}
    (hl : ∀ p, Tendsto (fun i => f i p) tailFilter (𝓝 (L p)))
    (hU : Approaches V U) (ha : ∀ k, Kills (pulled G (V k)) (f k)) :
    Kills (pulled G U) L := by
  apply Kills.of_generators
  rintro _ ⟨t,ht,p,hp,rfl⟩ q
  exact tendsto_nhds_unique (change_limit hl (hU t ht) p q)
    (tendsto_const_nhds.congr fun k => (ha k _ (Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨t,ht,p,hp,rfl⟩))).symm)

theorem Good.closed_failure {G : Set (RingOf I)}
    {U : MotionMatrix I} {V : ℕ → MotionMatrix I}
    (hU : Approaches V U) (bad : ∀ k, ¬Good (pulled G (V k)) h σ n) :
    ¬Good (pulled G U) h σ n := by
  choose f hg ha hf hn using fun k => normalize (bad k)
  obtain ⟨L,hgL,hne,hl⟩ := compact_moments f hg hn
  have hk := kills_limit hl hU ha
  intro b
  rcases Fails.limit hl hf with e | ⟨e,hz⟩
  · exact hne (b.inj _ hgL hk e)
  · exact hne (b.sep _ hgL hk e hz)

theorem uniform_grade {B : Type} (flow : B → MotionMatrix I) (G : Set (RingOf I))
    (compact : ∀ f : ℕ → B, ∃ b, Approaches (flow ∘ f) (flow b))
    (simple : ∀ b, SimpleOrbit (pulled G (flow b)) h σ)
    (r : ℕ) : ∃ n ≥ r, ∀ b, Good (pulled G (flow b)) h σ n := by
  by_contra! hn
  choose f hf using fun i => hn (r+i) (Nat.le_add_right _ _)
  obtain ⟨b,hb⟩ := compact f
  obtain ⟨m,hm⟩ := (simple b).sufficient
  let g (i : ℕ) := f (max m i)
  have hg : Approaches (flow ∘ g) (flow b) := by
    intro t ht j k
    apply (hb t ht j k).congr'
    filter_upwards [tail_le (eventually_ge_atTop m)] with i hi
    simp [g,max_eq_right hi]
  apply Good.closed_failure hg _ hm
  intro i he
  exact hf _ (he.higher (simple b).fixed (by omega : m ≤ r + max m i))

end SwitchingUES.Tensors
