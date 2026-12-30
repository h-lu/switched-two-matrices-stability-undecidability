/- Copyright 2026 Haibo Lu. SPDX-License-Identifier: Apache-2.0
Adapted from Impulsive/BergerWang.lean. See proof-run/records/trace.tsv and proof-run/licenses/.
Local changes: used the needed trace hypothesis directly, omitted the norm construction. -/
module
public import SwitchingUES.Proof.Reuse.TraceFlag
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace ImpulsiveProof
section AlgFlagProofs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A dimension bound on the absolute trace of every nonempty product gives uniform
bounds on products with a fixed small damping at each step. -/
theorem trace_products_scaled [Nontrivial E] {Pset : Set (E →L[ℝ] E)}
    (hbd : ∃ H : ℝ, ∀ P ∈ Pset, ‖P‖ ≤ H)
    (htr : ∀ l : List (E →L[ℝ] E), l ≠ [] → (∀ P ∈ l, P ∈ Pset) → |SwitchedDAE.tr E l.prod| ≤ (Module.finrank ℝ E : ℝ))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ‖(l.map (η • ·)).prod‖ ≤ M := by
  obtain ⟨H₀, hH₀⟩ := hbd
  let H := max 1 H₀
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH : ∀ P ∈ Pset, ‖P‖ ≤ H := fun P hP => (hH₀ P hP).trans (le_max_right _ _)
  let 𝒜 : Subalgebra ℝ (E →L[ℝ] E) := Algebra.adjoin ℝ Pset
  obtain ⟨F⟩ := exists_alg_flag 𝒜
  have hFr : 0 < F.r := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    have := F.last
    rw [h0, F.first] at this
    exact bot_ne_top this
  -- Choose a finite spanning set for 𝒜 consisting of finite products from Pset
  let prods : Set (E →L[ℝ] E) := {X | ∃ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) ∧ X = l.prod}
  have hspan_prods : Submodule.span ℝ prods = 𝒜.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      induction l with
      | nil => exact 𝒜.one_mem
      | cons P l ih =>
        exact 𝒜.mul_mem (Algebra.subset_adjoin (hl P List.mem_cons_self))
          (ih fun P' hP' => hl P' (List.mem_cons_of_mem _ hP'))
    · let B : Subalgebra ℝ (E →L[ℝ] E) :=
        { carrier := (Submodule.span ℝ prods : Set (E →L[ℝ] E))
          add_mem' := Submodule.add_mem _
          zero_mem' := Submodule.zero_mem _
          one_mem' := Submodule.subset_span ⟨[], by simp, by simp⟩
          mul_mem' := by
            intro x y hx hy
            induction hx using Submodule.span_induction with
            | mem a ha =>
              obtain ⟨la, hla, rfl⟩ := ha
              induction hy using Submodule.span_induction with
              | mem b hb =>
                obtain ⟨lb, hlb, rfl⟩ := hb
                refine Submodule.subset_span ⟨la ++ lb, ?_, by simp⟩
                intro P hP
                rcases List.mem_append.mp hP with h | h
                · exact hla P h
                · exact hlb P h
              | zero => simp
              | add b₁ b₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
              | smul c b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
            | zero => simp
            | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
            | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
          algebraMap_mem' := fun r => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp, by simp⟩) }
      exact Algebra.adjoin_le (S := B) (fun P hP => Submodule.subset_span ⟨[P], by simpa, by simp⟩)
  obtain ⟨s, hs_sub, _, hs_span, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ prods
  have hs_span_𝒜 : Submodule.span ℝ (↑s : Set (E →L[ℝ] E)) = 𝒜.toSubmodule := by
    rw [hs_span, hspan_prods]
  -- Bound diagonal projections on ALL products (empty and nonempty)
  choose Ki hKi_nn hKi_bd using fun i : Fin F.r => F.trace_control_on i hs_span_𝒜
  let K : ℝ := max (1 + ∑ i : Fin F.r, ‖F.compProj i‖)
    (1 + (∑ i : Fin F.r, Ki i) * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)))
  have hK1 : 1 ≤ K := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _))
    (le_max_left _ _)
  have hdiag : ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ∀ i : Fin F.r, ∀ x ∈ F.V (i.val + 1), ‖F.compProj i (l.prod x)‖ ≤ K * ‖x‖ := by
    intro l hl i x hx
    cases l with
    | nil =>
      simp only [List.prod_nil, one_apply_eq_self]
      calc ‖F.compProj i x‖
          ≤ ‖F.compProj i‖ * ‖x‖ := (F.compProj i).le_opNorm x
        _ ≤ K * ‖x‖ := by
            gcongr
            exact le_trans (by
              have := Finset.single_le_sum (fun j _ => norm_nonneg (F.compProj j)) (Finset.mem_univ i)
              linarith) (le_max_left _ _)
    | cons P l' =>
      have hl_mem : (P :: l').prod ∈ 𝒜 := by
        have h : ∀ w : List (E →L[ℝ] E), (∀ Q ∈ w, Q ∈ Pset) → w.prod ∈ 𝒜 := by
          intro w hw
          induction w with
          | nil => exact 𝒜.one_mem
          | cons Q w ih =>
            exact 𝒜.mul_mem (Algebra.subset_adjoin (hw Q List.mem_cons_self))
              (ih fun Q' hQ' => hw Q' (List.mem_cons_of_mem _ hQ'))
        exact h (P :: l') hl
      have htr_bd : ∀ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)| ≤ (Module.finrank ℝ E : ℝ) := by
        intro Y hY
        obtain ⟨lY, hlY, rfl⟩ := hs_sub hY
        have hmul_ne : lY ++ (P :: l') ≠ [] := by simp
        have hmul_mem : ∀ Q ∈ lY ++ (P :: l'), Q ∈ Pset := fun Q hQ =>
          (List.mem_append.mp hQ).elim (hlY Q) (hl Q)
        rw [← List.prod_append]
        exact htr _ hmul_ne hmul_mem
      have hsum_tr : ∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)| ≤
          (s.card : ℝ) * (Module.finrank ℝ E : ℝ) := by
        calc ∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)|
            ≤ ∑ _ ∈ s, (Module.finrank ℝ E : ℝ) := Finset.sum_le_sum htr_bd
          _ = (s.card : ℝ) * (Module.finrank ℝ E : ℝ) := by simp
      calc ‖F.compProj i ((P :: l').prod x)‖
          ≤ Ki i * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)|) * ‖x‖ :=
            hKi_bd i (P :: l').prod hl_mem x hx
        _ ≤ Ki i * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) * ‖x‖ := by
            have := hKi_nn i; gcongr
        _ ≤ K * ‖x‖ := by
            gcongr
            have hle_sum : Ki i ≤ ∑ j : Fin F.r, Ki j :=
              Finset.single_le_sum (fun j _ => hKi_nn j) (Finset.mem_univ i)
            have : Ki i * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) ≤
                (∑ j : Fin F.r, Ki j) * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) := by
              gcongr
            exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C, hC1, hC_bd⟩ := F.level_bound hK1 hH1 (fun P hP => Algebra.subset_adjoin hP) hH hdiag
    (F.r - 1) (by omega)
  have htop : F.V (F.r - 1 + 1) = ⊤ := by rw [Nat.sub_add_cancel hFr, F.last]
  have hpoly_all : ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ‖l.prod‖ ≤ C * (1 + (l.length : ℝ)) ^ (F.r - 1) := by
    intro l hl
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    exact hC_bd l hl x (htop.symm ▸ trivial)
  have hC_nn_term : ∀ k : ℕ, 0 ≤ C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k := fun k =>
    mul_nonneg (mul_nonneg (zero_le_one.trans hC1) (by positivity)) (pow_nonneg hη0 k)
  have htend : Tendsto (fun k : ℕ => C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hη0 with rfl | hηpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [hk.ne']
    · have hc : 0 < -Real.log η := by
        linarith [Real.log_neg hηpos hη1]
      have h1 := ((isLittleO_pow_exp_pos_mul_atTop (F.r - 1) hc).tendsto_div_nhds_zero)
      have h2 : Tendsto (fun k : ℕ => ((k : ℝ) ^ (F.r - 1)) * η ^ k) atTop (𝓝 0) := by
        have hcomp := h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        refine hcomp.congr fun k => ?_
        dsimp
        rw [div_eq_mul_inv, ← Real.exp_neg,
          show -(-Real.log η * (k : ℝ)) = (k : ℝ) * Real.log η by ring,
          Real.exp_nat_mul, Real.exp_log hηpos]
      have h3 : Tendsto (fun k : ℕ => ((1 + (k : ℝ)) ^ (F.r - 1)) * η ^ k) atTop (𝓝 0) := by
        have hshift : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (F.r - 1) * η ^ (k + 1)) atTop (𝓝 0) :=
          h2.comp (tendsto_add_atTop_nat 1)
        refine (show Tendsto (fun k : ℕ => η⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (F.r - 1) * η ^ (k + 1))) atTop (𝓝 0) by
          simpa using hshift.const_mul η⁻¹).congr fun k => ?_
        rw [Nat.cast_add, Nat.cast_one, pow_succ, add_comm (k : ℝ) 1]
        have hne : η ≠ 0 := hηpos.ne'
        field_simp [hne]
      simpa [mul_assoc] using h3.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k
  refine ⟨M, by
    change 1 ≤ 1 + ∑ k ∈ Finset.range N, C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hC_nn_term k],
    fun l hl => ?_⟩
  have hmap_prod : (l.map (η • ·)).prod = η ^ l.length • l.prod := by
    induction l with
    | nil => simp
    | cons P l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons,
        smul_mul_assoc, pow_succ']
      rw [ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)), mul_smul_comm, smul_smul]
  rw [hmap_prod, norm_smul, Real.norm_of_nonneg (pow_nonneg hη0 _)]
  calc η ^ l.length * ‖l.prod‖
      ≤ η ^ l.length * (C * (1 + (l.length : ℝ)) ^ (F.r - 1)) := by
        gcongr; exact hpoly_all l hl
    _ = C * (1 + (l.length : ℝ)) ^ (F.r - 1) * η ^ l.length := by ring
    _ ≤ M := by
        by_cases hlt : l.length < N
        · have := Finset.single_le_sum (fun k _ => hC_nn_term k) (Finset.mem_range.mpr hlt)
          linarith
        · have := (hN l.length (le_of_not_gt hlt)).le
          have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hC_nn_term k
          linarith

end AlgFlagProofs
end ImpulsiveProof
end
