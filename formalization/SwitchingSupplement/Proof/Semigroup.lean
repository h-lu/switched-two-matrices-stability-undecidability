module

public import SwitchingSupplement.Proof.Hull
public import SwitchingUES.Proof.Limits

/-! The normalized full hull semigroup and its bounded actions on successive flag quotients. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open Real (exp)
open Matrix (toEuclideanCLM)
open ImpulsiveProof

variable {l m n : ℕ} {V : Family l n} {A : Family m n}
    {B D : ℝ → Mat n ℝ} {s t c : ℝ}

def op (c : ℝ) (B : ℝ → Mat n ℝ) (t : ℝ) : Endom n :=
  exp (-(c*t)) • toEuclideanCLM (𝕜 := ℝ) (flow B t)

theorem op_norm (c : ℝ) (B : ℝ → Mat n ℝ) (t : ℝ) :
    ‖op c B t‖ = exp (-(c*t)) * ‖flow B t‖ := by
  rw [op,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Matrix.l2_opNorm_toEuclideanCLM]

theorem limit_op {f : ℕ → ℝ → Mat n ℝ}
    (he : Tendsto (fun i => flow (f i) t) tailFilter (𝓝 (flow B t))) (c : ℝ) :
    Tendsto (fun i => op c (f i) t) tailFilter (𝓝 (op c B t)) := by
  have e : Continuous (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) :=
    (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (e.continuousAt.tendsto.comp he).const_smul _

theorem scale_end (u v : ℝ) (P Q : Endom n) :
    (u • P) * (v • Q) = (u*v) • (P*Q) := by
  apply ContinuousLinearMap.ext
  intro x
  change u • P (v • Q x) = (u*v) • P (Q x)
  rw [map_smul,smul_smul]

variable [NeZero n]

theorem op_mul (c : ℝ) (hB : Hull V B) (hD : Hull V D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    op c (splice B D s) (s+t) = op c D t * op c B s := by
  unfold op
  rw [splice_flow hB hD hs ht,map_mul,scale_end,← Real.exp_add]
  rw [show -(c*(s+t)) = -(c*t) + -(c*s) by ring]

variable [NeZero l]

def semigroup (V : Family l n) : Submonoid (Endom n) where
  carrier := {M | ∃ B, Hull V B ∧ ∃ t, 0 ≤ t ∧ op (growth V) B t = M}
  one_mem' := by
    have h := listedHull (listed_const V 0)
    exact ⟨_,h,0,le_rfl,by simp [op,(hull_cap h).flow_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨D,hD,t,ht,rfl⟩ ⟨B,hB,s,hs,rfl⟩
    exact ⟨_,splice_hull hB hD s,_,add_nonneg hs ht,op_mul _ hB hD hs ht⟩

theorem op_mem (hb : Hull V B) (ht : 0 ≤ t) : op (growth V) B t ∈ semigroup V :=
  ⟨_,hb,_,ht,rfl⟩

theorem tr_bound {M : Endom n} (hM : M ∈ semigroup V) :
    |SwitchedDAE.tr (Space n) M| ≤ n := by
  obtain ⟨B,hb,t,ht,rfl⟩ := hM
  rw [op,map_smul,smul_eq_mul,abs_mul,abs_of_pos (Real.exp_pos _),trace_ident,
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hull_trace hb ht

abbrev algebraOf (V : Family l n) := Algebra.adjoin ℝ (semigroup V : Set (Endom n))
abbrev Flag (V : Family l n) := AlgFlag (algebraOf V)

theorem in_algebra {M : Endom n} (h : M ∈ semigroup V) : M ∈ algebraOf V :=
  Algebra.subset_adjoin h

theorem positive_length (F : Flag V) : 0 < F.r := by
  by_contra! h
  have e := F.last
  rw [Nat.eq_zero_of_le_zero h,F.first] at e
  exact bot_ne_top e

theorem bound_each (F : Flag V) (i : Fin F.r) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M ∈ semigroup V, ∀ x ∈ F.V (i.val+1),
      ‖F.compProj i (M x)‖ ≤ K * ‖x‖ := by
  obtain ⟨s,hs,_,hs',_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ
    (semigroup V : Set (Endom n))
  have e : Submodule.span ℝ (s : Set (Endom n)) = (algebraOf V).toSubmodule := by
    rw [hs',algebraOf,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  obtain ⟨C,hC,hb⟩ := F.trace_control_on i e
  refine ⟨max 1 (C * ∑ _ ∈ s, (n:ℝ)),le_max_left _ _,?_⟩
  intro M hM x hx
  apply (hb M (in_algebra hM) x hx).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y hY =>
    tr_bound ((semigroup V).mul_mem (hs hY) hM)) hC

def Bound (F : Flag V) (K : ℝ) : Prop := 1 ≤ K ∧
  ∀ i : Fin F.r, ∀ M ∈ semigroup V, ∀ x ∈ F.V (i.val+1), ‖F.compProj i (M x)‖ ≤ K * ‖x‖

theorem bound_exists (F : Flag V) : ∃ K, Bound F K := by
  choose K hK h using bound_each F
  let : NeZero F.r := ⟨(positive_length F).ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image K Finset.univ_nonempty
  exact ⟨K i,hK i,fun j M hM x hx =>
    (h j M hM x hx).trans (mul_le_mul_of_nonneg_right
      (hi j (Finset.mem_univ _)) (norm_nonneg _))⟩

end SwitchingUES.Supplement.Rank
