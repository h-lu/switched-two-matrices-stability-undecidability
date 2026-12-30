module

public import SwitchingUES.Proof.Growth
public import SwitchingUES.Proof.Reuse.TraceScaled

/-! Trace certificates for finite products of measurable transition matrices. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)
open Matrix (toEuclideanCLM)

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Endom (n : ℕ) := Space n →L[ℝ] Space n

/-- A coefficient on the full half-line attaining this endpoint. -/
def Reach (A : Family m n) (t : ℝ) (M : Mat n ℝ) :=
  ∃ B, Listed A B ∧ flow B t = M

theorem trace_ident (M : Mat n ℝ) :
    SwitchedDAE.tr (Space n) (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) = M.trace := by
  change LinearMap.trace ℝ _ (Matrix.toEuclideanLin M) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.trace_toLin_eq]

theorem trace_radius (M : Mat n ℝ) :
    |M.trace| ≤ n * gelfandRadius (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M) := by
  have h := SwitchedDAE.trace_bound (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M)
  rw [finrank_euclideanSpace_fin,trace_ident,Real.norm_eq_abs] at h
  exact h

theorem trace_norm (M : Mat n ℝ) : |M.trace| ≤ n * ‖M‖ :=
  (trace_radius M).trans (mul_le_mul_of_nonneg_left
    (gelfandRadius_le_norm (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M)) (Nat.cast_nonneg _))

variable [NeZero n] {M N : Mat n ℝ} {q : ℝ}

theorem Reach.mul (h : Reach A t M) (g : Reach A s N) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Reach A (t+s) (M*N) := by
  obtain ⟨B,hb,rfl⟩ := h
  obtain ⟨D,hd,rfl⟩ := g
  rw [add_comm]
  exact ⟨_,splice_listed hd hb s,flow_splice hd hb hs ht⟩

theorem Reach.norm (h : Reach A t M) (ht : 0 ≤ t) : ‖M‖ ≤ worst A t := by
  obtain ⟨_,hb,rfl⟩ := h
  exact le_worst hb ht

variable [NeZero m]

theorem reach_zero (A : Family m n) : Reach A 0 1 :=
  ⟨_,listed_const A 0,(listed_cap (listed_const A 0)).flow_zero⟩

theorem Reach.pow (h : Reach A t M) (ht : 0 ≤ t) (k : ℕ) :
    Reach A (k*t) (M^k) := by
  induction k with
  | zero => simpa using reach_zero A
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul h (by positivity) ht

theorem Reach.trace_le (h : Reach A t M) (ht : 0 ≤ t) (hq : growth A ≤ q) :
    |M.trace| ≤ n * exp (q*t) := by
  apply (trace_radius M).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_forall_gt
  intro b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have ha0 := (Real.exp_pos _).trans ha
  by_cases z : t = 0
  · subst t
    obtain ⟨_,hc,rfl⟩ := h
    rw [(listed_cap hc).flow_zero,map_one,gelfandRadius_one]
    simpa using hb
  have ht' := ht.lt_of_ne (Ne.symm z)
  have hqa : growth A < Real.log a / t :=
    hq.trans_lt ((lt_div_iff₀ ht').mpr ((Real.lt_log_iff_exp_lt ha0).mpr ha))
  obtain ⟨C,_,hc⟩ := growth_bound hqa
  refine lt_of_le_of_lt (gelfandRadius_le_of_bound (C := C) ha0.le ?_) ha'
  intro k
  have hk : 0 ≤ (k:ℝ)*t := by positivity
  rw [← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
  have he := hc _ hk
  rw [show Real.log a / t * (k*t) = k * Real.log a by field_simp,
    Real.exp_nat_mul,Real.exp_log ha0] at he
  exact ((h.pow ht k).norm hk).trans he

def unitOps (A : Family m n) (q : ℝ) : Set (Endom n) :=
  {Y | ∃ M, Reach A 1 M ∧ Y = exp (-q) • toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M}

omit [NeZero m] in
theorem unitOps_bound (A : Family m n) (q : ℝ) :
    ∃ H : ℝ, ∀ Y ∈ unitOps A q, ‖Y‖ ≤ H := by
  refine ⟨exp (-q) * worst A 1,?_⟩
  rintro Y ⟨M,h,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Matrix.l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_left (h.norm zero_le_one) (Real.exp_pos _).le

omit [NeZero n] [NeZero m] in
private theorem scale_op (u v : ℝ) (P Q : Endom n) :
    (u • P) * (v • Q) = (u*v) • (P*Q) := by
  apply ContinuousLinearMap.ext
  intro x
  change u • P (v • Q x) = (u*v) • P (Q x)
  rw [map_smul,smul_smul]

theorem product_endpoint (l : List (Endom n)) (h : ∀ Y ∈ l, Y ∈ unitOps A q) :
    ∃ M, Reach A l.length M ∧ l.prod = exp (-(q*l.length)) • toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M := by
  induction l with
  | nil => exact ⟨1,by simpa using reach_zero A,by simp⟩
  | cons Y l ih =>
    obtain ⟨N,hN,rfl⟩ := h Y List.mem_cons_self
    obtain ⟨M,hM,e⟩ := ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ))
    refine ⟨N*M,?_,?_⟩
    · rw [List.length_cons,Nat.cast_succ,add_comm]
      exact hN.mul hM zero_le_one (Nat.cast_nonneg _)
    rw [List.prod_cons,e,List.length_cons,Nat.cast_succ,
      show -(q*(l.length+1:ℝ)) = -q + -(q*l.length) by ring,
      Real.exp_add,map_mul,scale_op]

omit [NeZero m] in
theorem endpoint_product (A : Family m n) (q b : ℝ) (k : ℕ) (h : Reach A k M) :
    ∃ l : List (Endom n), (∀ Y ∈ l, Y ∈ unitOps A q) ∧
      (l.map (exp (-b) • ·)).prod = exp (-((q+b)*k)) • toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M := by
  obtain ⟨B,hB,rfl⟩ := h
  induction k generalizing B with
  | zero => exact ⟨[],by simp,by simp [(listed_cap hB).flow_zero]⟩
  | succ k ih =>
    obtain ⟨l,hl,e⟩ := ih B hB
    let N := flow (shift B k) 1
    let Y := exp (-q) • toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N
    have y : Y ∈ unitOps A q :=
      ⟨_,⟨_,shift_listed hB (Nat.cast_nonneg k),rfl⟩,rfl⟩
    refine ⟨Y :: l,fun Z hz => (List.mem_cons.mp hz).elim (fun h => h.symm ▸ y) (hl Z),?_⟩
    rw [List.map_cons,List.prod_cons,e,Nat.cast_succ,(listed_cap hB).cocycle
      (Nat.cast_nonneg _) zero_le_one,map_mul]
    unfold Y N
    rw [smul_smul,scale_op,← Real.exp_add,← Real.exp_add]
    ring_nf

end SwitchingUES
