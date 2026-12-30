module

public import SwitchingUES.Proof.Separation
public import SwitchingUES.Proof.Limits

/-! Normalized counterexamples at a fixed grade form a compact family. Limits are taken on all polynomials. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}

open Filter
open scoped Topology

variable {A : Ideal (RingOf I)} {h : I} {σ : I → ℂ} {L : Moment I}

def Fails (h : I) (σ : I → ℂ) (n : ℕ) (L : Moment I) :=
  slice L h = 0 ∨ (Even σ L ∧ L (X h ^ n) = 0)

theorem Fails.scale (b : Fails h σ n L) (c : ℂ) : Fails h σ n (c • L) := by
  rcases b with e | ⟨a,e⟩
  · left
    apply LinearMap.ext
    intro p
    rw [slice_apply,LinearMap.smul_apply,← slice_apply,e]
    exact smul_zero _
  · refine .inr ⟨fun m w => ?_,by rw [LinearMap.smul_apply,e,smul_zero]⟩
    rw [LinearMap.smul_apply,smul_eq_mul,mul_left_comm,a]

theorem Fails.limit {f : ℕ → Moment I} (hl : ∀ p, Tendsto (fun i => f i p) tailFilter (𝓝 (L p)))
    (b : ∀ i, Fails h σ n (f i)) : Fails h σ n L := by
  have hf := (Eventually.of_forall (f := tailFilter) b).frequently
  rcases frequently_or_distrib.mp hf with e|e
  · left
    apply LinearMap.ext
    intro p
    exact tendsto_nhds_unique_of_frequently_eq (hl _) tendsto_const_nhds
      (e.mono fun i hi => by change slice (f i) h p = _; rw [hi])
  · refine .inr ⟨fun m w => ?_,tendsto_nhds_unique_of_frequently_eq
      (hl _) tendsto_const_nhds (e.mono fun _ hi => hi.2)⟩
    exact tendsto_nhds_unique_of_frequently_eq ((hl _).const_mul _) (hl _)
      (e.mono fun _ hi => hi.1 m w)

def tuple (n : ℕ) (L : Moment I) (w : Fin n → I) := L (word w)

variable [Fintype I]

theorem normalize (hbad : ¬ Good A h σ n) :
    ∃ L : Moment I, Grade n L ∧ Kills A L ∧ Fails h σ n L ∧ ‖tuple n L‖ = 1 := by
  classical
  have hx : ∃ L, Grade n L ∧ Kills A L ∧ Fails h σ n L ∧ L ≠ 0 := by
    by_contra! e
    exact hbad ⟨fun L hg ha hz => e L hg ha (.inl hz),
      fun L hg ha he hz => e L hg ha (.inr ⟨he,hz⟩)⟩
  obtain ⟨L,hg,ha,hf,hn⟩ := hx
  have hp : ‖tuple n L‖ ≠ 0 := norm_ne_zero_iff.mpr fun he =>
    hn (hg.zero (fun w => congrFun he w))
  let c : ℂ := (‖tuple n L‖ : ℂ)⁻¹
  refine ⟨c • L,fun hm w => ?_,fun p h => ?_,hf.scale c,?_⟩
  · rw [LinearMap.smul_apply,hg hm,smul_zero]
  · rw [LinearMap.smul_apply,ha _ h,smul_zero]
  · change ‖c • tuple n L‖ = 1
    simp [norm_smul,c,hp]

theorem compact_moments (f : ℕ → Moment I) (hg : ∀ i, Grade n (f i))
    (hu : ∀ i, ‖tuple n (f i)‖ = 1) :
    ∃ L, Grade n L ∧ L ≠ 0 ∧ ∀ p, Tendsto (fun i => f i p) tailFilter (𝓝 (L p)) := by
  classical
  obtain ⟨u,h⟩ := tail_limit (fun i => tuple n (f i)) (r := 1) fun i => (hu i).le
  have hl (p : RingOf I) : ∃ z, Tendsto (fun i => f i p) tailFilter (𝓝 z) := by
    induction p using word_induct with
    | hw m w =>
      by_cases he : m = n
      · subst m
        exact ⟨_,tendsto_pi_nhds.mp h w⟩
      · exact ⟨0,tendsto_const_nhds.congr fun i => (hg i he w).symm⟩
    | hs c p hp =>
      obtain ⟨z,hz⟩ := hp
      exact ⟨_, (hz.const_smul c).congr fun i => (map_smul (f i) c p).symm⟩
    | ha p q hp hq =>
      obtain ⟨z,hz⟩ := hp
      obtain ⟨y,hy⟩ := hq
      exact ⟨_, (hz.add hy).congr fun i => (map_add (f i) p q).symm⟩
  choose l e using hl
  let L : Moment I := {
    toFun := l
    map_add' := fun p q => tendsto_nhds_unique (e _) (((e p).add (e q)).congr
      fun i => (map_add (f i) p q).symm)
    map_smul' := fun c p => tendsto_nhds_unique (e _) (((e p).const_smul c).congr
      fun i => (map_smul (f i) c p).symm) }
  refine ⟨L,fun hm w => ?_,?_,e⟩
  · exact tendsto_nhds_unique (e _) (tendsto_const_nhds.congr fun i => (hg i hm w).symm)
  · have hu' : ‖u‖ = 1 := tendsto_nhds_unique h.norm
      (tendsto_const_nhds.congr fun i => (hu i).symm)
    intro hz
    have e' : u = tuple n L := funext fun w => tendsto_nhds_unique (tendsto_pi_nhds.mp h w) (e _)
    rw [hz] at e'
    change u = 0 at e'
    simp [e'] at hu'

end SwitchingUES.Tensors
