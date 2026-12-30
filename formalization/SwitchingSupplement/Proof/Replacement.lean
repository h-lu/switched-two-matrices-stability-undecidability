module

public import SwitchingSupplement.Proof.Optimal

/-! A finite rank-one change at the maximum. The adjoint and state are preserved in turn. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Rank


open Matrix Real

variable {m n : ℕ} {V : Family m n} {A F : ℝ → Mat n ℝ}
    {p : ℝ → State n} {q x : State n} {M : Mat n ℝ} {T t δ c : ℝ}

theorem rank_annihilates (h : M.rank ≤ 1) (hne : q ᵥ* M ≠ 0) (hz : q ⬝ᵥ (M *ᵥ x) = 0) :
    M *ᵥ x = 0 := by
  obtain ⟨v,hv⟩ := (finrank_le_one_iff (K := ℝ) (V := LinearMap.range M.mulVecLin)).mp h
  have span (y : State n) : ∃ r : ℝ, r • (v : State n) = M *ᵥ y := by
    obtain ⟨r,hr⟩ := hv ⟨_,y,rfl⟩
    exact ⟨r,congrArg Subtype.val hr⟩
  have hq : q ⬝ᵥ (v : State n) ≠ 0 := by
    intro h0
    apply hne
    funext i
    obtain ⟨r,hr⟩ := span (Pi.single i 1)
    have he := congrArg (q ⬝ᵥ ·) hr
    rw [dotProduct_smul,h0,smul_zero,dotProduct_mulVec,dotProduct_single,mul_one] at he
    exact he.symm
  obtain ⟨r,hr⟩ := span x
  rw [← hr,dotProduct_smul,smul_eq_mul] at hz
  rw [← hr,(mul_eq_zero.mp hz).resolve_right hq,zero_smul]

theorem split_set (hp : Solves (adjointLaw A) p) (hf : AEMeasurable F time) :
    ∃ E : Set ℝ, MeasurableSet E ∧ ∀ᵐ t ∂time, (t ∈ E ↔ p t ᵥ* F t = 0) := by
  have cp : ContinuousOn p (Ici 0) := by
    intro t ht
    have h : t < t+1 := by linarith
    apply (ac_on (hp.1 _ (lt_of_le_of_lt ht h).le) (lt_of_le_of_lt ht h).le t
      ⟨ht,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with u hu hu' using ⟨hu,hu'.le⟩
  have g : AEMeasurable p time := cp.aemeasurable measurableSet_Ici
  have c : Continuous (fun y : State n × Mat n ℝ => y.1 ᵥ* y.2) := by
    unfold Matrix.vecMul dotProduct
    fun_prop
  have a : AEMeasurable (fun t => p t ᵥ* F t) time :=
    c.measurable.comp_aemeasurable (g.prodMk hf)
  refine ⟨{t | a.mk _ t = 0},measurableSet_eq_fun a.measurable_mk measurable_const,?_⟩
  filter_upwards [a.ae_eq_mk] with t ht
  exact iff_of_eq (congrArg (· = 0) ht.symm)

variable [NeZero n]

theorem first_variation (h : Supports V q x c) (hA : Hull V A)
    (hp : Solves (adjointLaw A) p) (hq : p T = q) (ho : optimal A q x c T)
    (ht : 0 < t) (he : t ≤ T) (hd : HasDerivAt (flow A) (A t * flow A t) t)
    (hδ : 0 < δ) (hr : Relative V (A t) M δ) :
    p t ⬝ᵥ (M *ᵥ (flow A t *ᵥ x)) = 0 := by
  have e := running_eq h hA hp hq ho ht he hd
  have f := insertion_le h hA hp hq ho ht.le he _ hr.1
  have g := insertion_le h hA hp hq ho ht.le he _ hr.2
  rw [add_mulVec,dotProduct_add,e] at f
  rw [add_mulVec,dotProduct_add,e,smul_mulVec,dotProduct_smul,smul_eq_mul,neg_mul] at g
  refine le_antisymm (by linarith) ?_
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ δ * (p t ⬝ᵥ (M *ᵥ (flow A t *ᵥ x)))) hδ

theorem preserves_optimum (h : Supports V q x c) (hA : Hull V A)
    (ho : optimal A q x c T) (hT : 0 ≤ T) (hf : AEMeasurable F time)
    (hδ : 0 < δ) (hr : ∀ᵐ t ∂time, (F t).rank ≤ 1 ∧ Relative V (A t) (F t) δ) :
    optimal (fun t => A t + F t) q x c T := by
  classical
  obtain ⟨p,hp,hq⟩ := adjoint_final hA q hT
  obtain ⟨E,hE,he⟩ := split_set hp hf
  let D := fun t => A t + E.indicator F t
  have hD : Hull V D := by
    refine ⟨hA.1.add (hf.indicator hE),?_⟩
    filter_upwards [hA.2,hr] with t ht e
    unfold D
    by_cases u : t ∈ E
    · rw [indicator_of_mem u]; exact e.2.1
    rw [indicator_of_notMem u,add_zero]
    exact ht
  have dp : Solves (adjointLaw D) p := by
    refine ⟨hp.1,?_⟩
    filter_upwards [hp.2,he] with t ht e
    suffices eq : (adjointLaw D t) *ᵥ p t = (adjointLaw A t) *ᵥ p t by rw [eq]; exact ht
    simp only [adjointLaw,neg_mulVec,mulVec_transpose,D,vecMul_add]
    by_cases u : t ∈ E
    · rw [indicator_of_mem u,e.mp u,add_zero]
    rw [indicator_of_notMem u,vecMul_zero,add_zero]
  have od : optimal D q x c T := by
    unfold optimal
    rw [← suffix_pairing hD dp hq le_rfl hT,(hull_cap hD).flow_zero,
      ← (hull_cap hA).flow_zero,suffix_pairing hA hp hq le_rfl hT]
    exact ho
  have ha : Hull V (fun t => A t + F t) :=
    ⟨hA.1.add hf,hr.mono fun _ hr' => hr'.2.1⟩
  have hu := (hull_cap ha).unique (x := fun t => flow D t *ᵥ x) hT
    (((hull_cap hD).solves x).1 _ hT) (by
      filter_upwards [ae_time.mp ((hull_cap hD).solves x).2,ae_time.mp he,ae_time.mp hr,
        ae_time.mp (hull_cap hD).flow_deriv,ae_time.mp ae_time_pos] with t ht e r d ht'
      intro hu
      have ep : 0 ≤ t := hu.1
      suffices eq : (A t + F t) *ᵥ (flow D t *ᵥ x) = D t *ᵥ (flow D t *ᵥ x) by
        rw [eq]; exact ht ep
      by_cases u : t ∈ E
      · rw [show D t = A t + F t from by simp [D,u]]
      have ed : D t = A t := by simp [D,u]
      have hd := first_variation h hD dp hq od (ht' ep) hu.2 (d ep) hδ
        (M := F t) (by rw [ed]; exact (r ep).2)
      have hz := rank_annihilates (r ep).1 (mt (e ep).mpr u) hd
      rw [ed,add_mulVec,hz,add_zero])
  rw [(hull_cap hD).flow_zero,one_mulVec] at hu
  unfold optimal
  rw [← hu]
  exact od

end SwitchingUES.Supplement.Rank
