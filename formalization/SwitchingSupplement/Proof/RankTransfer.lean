module

public import SwitchingSupplement.Proof.Products
public import SwitchingSupplement.Proof.Replacement

/-! Supporting scalar objectives on each finite horizon and transfer of the maximal exponent through one rank-one mode change. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open ImpulsiveProof
open Real (exp)
open Matrix
variable {l m n : ℕ} {V : Family l n} {A : Family m n} {U : Endom n}
  {x y : Space n} {T K : ℝ}

def rowOfMap (U : Endom n) (y : Space n) :=
  vecMul y.ofLp ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm U)

theorem objective_eq (U : Endom n) (y x : Space n) (M : Mat n ℝ) :
    inner ℝ y (U ((toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) M x)) = rowOfMap U y ⬝ᵥ (M.mulVec x.ofLp) := by
  obtain ⟨N,rfl⟩ := (toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).surjective U
  erw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,
    ofLp_toEuclideanCLM,star_trivial,dotProduct_mulVec,rowOfMap,StarAlgEquiv.symm_apply_apply]

theorem objective_bound (h : ‖U‖ ≤ K) (b : ‖x‖ ≤ 1) (e : ‖y‖ = 1) (M : Mat n ℝ) :
    rowOfMap U y ⬝ᵥ M.mulVec x.ofLp ≤ K * ‖M‖ := by
  rw [← objective_eq]
  refine (real_inner_le_norm _ _).trans ?_
  rw [e,one_mul]
  refine (U.le_opNorm _).trans (mul_le_mul h ?_ (norm_nonneg _) ((norm_nonneg _).trans h))
  simpa [l2_opNorm_toEuclideanCLM] using
    (((toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) M).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))

variable [NeZero n] [NeZero l] [NeZero m]

omit [NeZero m] in
theorem Contact.support (h : Contact V A T K) :
    ∃ B, Hull A B ∧ ∃ q x, Supports V q x (growth V) ∧ optimal B q x (growth V) T ∧
      ∀ M : Mat n ℝ, q ⬝ᵥ M.mulVec x ≤ K * ‖M‖ := by
  obtain ⟨U,x,a,b,w,B,hB,z⟩ := h
  let y := U (op (growth V) B T x)
  have e : ‖y‖ = 1 := z
  have f (D : ℝ → Mat n ℝ) (t : ℝ) : inner ℝ y (U (op (growth V) D t x)) =
      (exp (growth V * t))⁻¹ * (rowOfMap U y ⬝ᵥ (flow D t).mulVec x.ofLp) := by
    rw [op,_root_.smul_apply,map_smul,inner_smul_right,Real.exp_neg,objective_eq]
  refine ⟨B,hB,rowOfMap U y,x.ofLp,?_,?_,objective_bound a b e⟩
  · intro D hd t ht
    have p := real_inner_le_norm y (U (op (growth V) D t x))
    rw [f,e,one_mul] at p
    have r := p.trans (w _ (op_mem hd ht))
    rwa [inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at r
  have p := f B T
  change inner ℝ y y = _ at p
  rw [real_inner_self_eq_norm_sq,e,one_pow] at p
  exact ((inv_mul_eq_one₀ (Real.exp_pos _).ne').mp p.symm).symm

omit [NeZero l] in
theorem growth_lower_of_endpoints {c : ℝ} (a : 1 ≤ K)
    (h : ∀ t, 0 < t → exp (c*t) ≤ K * worst A t) : c ≤ growth A := by
  by_contra! ne
  obtain ⟨b,u,v⟩ := exists_between ne
  obtain ⟨C,hC,q⟩ := growth_bound u
  have p := zero_lt_one.trans_le a
  have d := sub_pos.mpr v
  let t := K*C/(c-b)
  have tp : 0 < t := div_pos (mul_pos p hC) d
  have z : K*C < exp ((c-b)*t) :=
    (lt_add_one _).trans_le (by rw [show (c-b)*t=K*C from mul_div_cancel₀ _ d.ne']
                                exact Real.add_one_le_exp _)
  rw [sub_mul,Real.exp_sub,lt_div_iff₀ (Real.exp_pos _),mul_assoc] at z
  exact z.not_ge ((h t tp).trans (mul_le_mul_of_nonneg_left (q t tp.le) p.le))

theorem replace_mode (h : Inside A V) (g : growth A = growth V)
    {i : Fin m} {D : Mat n ℝ} (r : D.rank ≤ 1) {d : ℝ} (a : 0 < d)
    (e : Relative V (A i) D d) : growth (alter A i D) = growth V := by
  obtain ⟨F⟩ := exists_alg_flag (algebraOf V)
  obtain ⟨K,hK⟩ := bound_exists (V := V) F
  refine le_antisymm (alter_inside h i e.1).growth (growth_lower_of_endpoints hK.1 ?_)
  intro t ht
  obtain ⟨B,hb,q,x,s,u,b⟩ :=
    (contact_of_failure hK h ht.le (no_strict_bound F h ht g)).support
  obtain ⟨E,hE,v,j⟩ := alter_law h hb e r
  have z := preserves_optimum s (h.hull hb) u ht.le hE a j
  rw [show exp _ = _ from z.symm]
  exact (b _).trans (mul_le_mul_of_nonneg_left (hull_worst v ht.le) (zero_le_one.trans hK.1))

end SwitchingUES.Supplement.Rank
