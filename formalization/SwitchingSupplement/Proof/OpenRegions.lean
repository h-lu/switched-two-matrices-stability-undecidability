module

public import SwitchingSupplement.Proof.OpenTests

/-! The necessary directions for zero and UES regions, without a sign promise. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Regions


open FeedbackProof FeedbackProof.Eff Tables

variable {m n p R L : ℕ} [NeZero m] [NeZero n] {A : Table p m n ℚ} {s : Point p}

theorem positive (h : Control A R L) (hs : s ∈ cube p) :
    0 < growth (atPoint A s) ↔ ∃ x, lowerTest A R L x ∧ InRecord (record x) s := by
  rw [lower_grid_iff (h.radius _ hs)]
  simp only [zero_mul,Real.exp_zero,mul_one]
  constructor
  · rintro ⟨N,k,hN,hk,X,hx,htr⟩
    obtain ⟨q,a,hq,ha,b,w⟩ := near hs R L N k (show 0 ≤ 2*(n:ℝ) by positivity)
      (sub_pos.mpr htr)
    obtain ⟨Y,hy,e⟩ := compare h hs hq ha (inWindow.mp b) hk hx
    obtain ⟨U,hU,rfl⟩ := (product_eq A q N k Y).mp hy
    refine ⟨(q,a,N,k,0),⟨hq,ha,hN,hk,U,hU,?_⟩,b⟩
    have z : (n:ℝ) + (n:ℝ)*(tol R N k : ℝ) +
        (n:ℝ)*(↑((linearError R L N k:ℚ)*a):ℝ) < |(tr n U : ℝ)| := by
      rw [trace_correct]
      linarith [trace_close e]
    exact_mod_cast z
  rintro ⟨⟨q,a,N,k,z⟩,⟨hq,ha,hN,hk,U,hU,w⟩,b⟩
  have hy := (product_eq A q N k _).mpr ⟨U,hU,rfl⟩
  have hb := inWindow.mp (show InRecord (window q a) s from b)
  obtain ⟨X,hx,e⟩ := compare h hq hs ha (fun i => (abs_sub_comm _ _).trans_lt (hb i)) hk hy
  have w' : (n:ℝ) + (n:ℝ)*(tol R N k : ℝ) +
      (n:ℝ)*(↑((linearError R L N k:ℚ)*a):ℝ) < |(tr n U : ℝ)| := by exact_mod_cast w
  rw [trace_correct] at w'
  exact ⟨N,k,hN,hk,X,hx,lt_of_add_lt_add_right (w'.trans_le (trace_close e))⟩

theorem negative (h : Control A R L) (hs : s ∈ cube p) :
    growth (atPoint A s) < 0 ↔ ∃ x, upperTest A R L x ∧ InRecord (record x) s := by
  rw [upper_grid_iff (h.radius _ hs)]
  simp only [zero_mul,Real.exp_zero,Rat.cast_add]
  constructor
  · rintro ⟨N,k,z,hN,hk,hz,w⟩
    obtain ⟨q,a,hq,ha,b,w'⟩ := near hs R L N k (show 0 ≤ 2*(n:ℝ)^2 by positivity)
      (sub_pos.mpr w)
    refine ⟨(q,a,N,k,z),⟨hq,ha,hN,hk,?_,?_⟩,b⟩
    · have u : (z:ℝ) + 2*(n:ℝ)^2 * (↑((linearError R L N k:ℚ)*a) : ℝ) +
          (tol R N k:ℝ) < 1 := by linarith
      exact_mod_cast u
    intro U hU
    have hy := (product_eq A q N k _).mpr ⟨U,hU,rfl⟩
    obtain ⟨X,hx,e⟩ := compare h hq hs ha
      (fun i => (abs_sub_comm _ _).trans_lt (inWindow.mp b i)) hk hy
    have u := (size_close e).trans (add_le_add_left (hz X hx) _)
    rw [← mass_correct] at u
    exact_mod_cast u
  rintro ⟨⟨q,a,N,k,z⟩,⟨hq,ha,hN,hk,w,all⟩,b⟩
  let E := (linearError R L N k:ℚ)*a
  refine ⟨N,k,z + 2*(n:ℚ)^2*E,hN,hk,?_,by exact_mod_cast w⟩
  intro X hx
  have hb := inWindow.mp (show InRecord (window q a) s from b)
  obtain ⟨Y,hy,e⟩ := compare h hs hq ha hb hk hx
  obtain ⟨U,hU,rfl⟩ := (product_eq A q N k Y).mp hy
  have z' : (mass n U:ℝ) ≤ (z:ℝ) + (n:ℝ)^2*E := by exact_mod_cast all U hU
  rw [mass_correct] at z'
  have t := (size_close e).trans (add_le_add_left z' _)
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast]
  change size X ≤ _ + _ * (E : ℝ)
  apply t.trans
  unfold E
  exact le_of_eq (by ring)

theorem printed (A : Table p m n ℚ) :
    (∃ e, {s ∈ cube p | UES (atPoint A s)} = printedOpen p e) ∧
    (∃ e, {s ∈ cube p | HasExponent (atPoint A s) 0} = closedAt p e) := by
  obtain ⟨R,L,h⟩ := control A
  obtain ⟨e,he⟩ := emit (cUpper A R L).to_re cRecord
  obtain ⟨u,hu⟩ := emit (Eff.or (cUpper A R L) (cLower A R L)).to_re cRecord
  have aux (s : Point p) {f : ℕ} {P : Trial p → Prop}
      (hf : ∀ b, Prints f b ↔ ∃ x, P x ∧ record x = b) :
      s ∈ printedOpen p f ↔ s ∈ cube p ∧ ∃ x, P x ∧ InRecord (record x) s := by
    simp only [printedOpen,mem_ofPred_eq,hf]
    constructor
    · rintro ⟨hs,_,⟨x,hx,rfl⟩,b⟩
      exact ⟨hs,x,hx,b⟩
    rintro ⟨hs,x,hx,b⟩
    exact ⟨hs,_,⟨x,hx,rfl⟩,b⟩
  constructor
  · refine ⟨e,?_⟩
    ext s
    rw [aux s he,mem_ofPred_eq,ues_iff]
    exact and_congr_right fun hs => negative h hs
  refine ⟨u,?_⟩
  ext s
  rw [closedAt,Set.mem_sdiff,aux s hu,mem_ofPred_eq,(has_growth _).zero_iff]
  refine and_congr_right fun hs => ?_
  simp only [hs,true_and,or_and_right,exists_or,← negative h hs,← positive h hs]
  rw [← ne_iff_lt_or_gt, not_not]

end SwitchingUES.Supplement.Regions
