module

public import SwitchingUES.Proof.Character
public import SwitchingUES.Proof.Pullback

/-! Uniform recovery of a normalized root from a nonzero even annihilator. A finite subfamily bounds the degree of the polynomials to be evaluated independently of the flow. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


variable {A : Ideal (RingOf I)} {h : I} {σ x : I → ℂ} {L : Moment I}

theorem Pure.cut (e : Pure h x L) (i : I) : Pure h x (slice L i) := by
  intro j
  rw [slice_comm,e j,slice_smul,slice_comm L h i]

theorem chart_cut (hl : Grade (n+1) L) (i h : I) (p : RingOf I) :
    chart h (n+1) L (X i * p) = chart h n (slice L i) p := by
  induction n generalizing L with
  | zero =>
    rw [chart_succ,chart,chart]
    have hz : slice L h (X i * p) = 0 := by
      induction p using word_induct with
      | hw m w => rw [← word_cons]; exact Grade.big (hl.slice h) (by omega) _
      | hs c p hp => rw [mul_smul_comm,map_smul,hp,smul_zero]
      | ha p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
    rw [hz,add_zero,slice_apply]
  | succ n ih =>
    rw [chart_succ,ih (hl.slice h),chart_succ,slice_apply,slice_comm]

variable [Fintype I]

theorem chart_change (p : RingOf I) (h : I) :
    ∃ b, ∀ n ≥ b, ∀ (L : Moment I) (x : I → ℂ), Grade n L → Pure h x L →
      ∀ U : Matrix I I ℝ, chart h n L (change U p) =
        eval x (change U p) * L (X h ^ n) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun n _ L x hl _ U => ?_⟩
    rw [change_C,eval_C,C_eq_smul_one,map_smul,smul_eq_mul,hl.one]
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨max a b,fun n hn L x hl he U => by
      rw [map_add,map_add,map_add,ha n (by omega) L x hl he,hb n (by omega) L x hl he,add_mul]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun n hn L x hl he U => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [map_mul,change_X,Finset.mul_sum,map_sum,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, mul_comm (change U p),C_mul',map_smul,smul_eq_mul,
        chart_cut hl,ha _ (by omega) _ _ (hl.slice j) (he.cut j),he j,
        LinearMap.smul_apply,smul_eq_mul,slice_apply,← pow_succ',← C_mul',map_mul,
        map_mul,eval_C,eval_X]
      ring

omit [Fintype I] in
theorem root_span {G : Set (RingOf I)} (hx : ∀ p ∈ G, eval x p = 0) :
    Root (Ideal.span G) x := by
  have e : Ideal.span G ≤ atPoint x := Ideal.span_le.mpr (fun p hp => mem_atPoint.mpr (hx p hp))
  exact fun _ hp => mem_atPoint.mp (e hp)

theorem extraction_bound (G : Set (RingOf I)) (h : I) :
    ∃ b, ∀ n ≥ b, ∀ (L : Moment I) (x : I → ℂ), Grade n L → Pure h x L →
      L (X h ^ n) ≠ 0 → ∀ U : MotionMatrix I,
      Kills (pulled G U) L → Root (pulled G U) x := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := RingOf I) G).mp
    (IsNoetherian.noetherian _)
  choose N hN using fun p : RingOf I => chart_change p h
  refine ⟨s.sup N,fun n hn L x hl hx hz U hk => root_span ?_⟩
  rintro _ ⟨t,ht,p,hp,rfl⟩
  have hu : p ∈ Ideal.span (s : Set (RingOf I)) := by
    change p ∈ Submodule.span (RingOf I) (s : Set (RingOf I))
    rw [← he]
    exact Submodule.subset_span hp
  rw [eval_change]
  refine root_span (G := (s : Set (RingOf I))) ?_ _ hu
  intro q hq
  have eq := hN q n (le_trans (Finset.le_sup hq) hn) L x hl hx (U t)
  rw [chart_kills h n hk _ (Ideal.subset_span ⟨t,ht,q,hs hq,rfl⟩),eval_change] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right hz

theorem recover (G : Set (RingOf I)) (h : I) :
    ∃ b, ∀ n ≥ b, ∀ (U : MotionMatrix I) (σ : I → ℂ),
      σ h = 1 → (∀ i, σ i * σ i = 1) → Good (pulled G U) h σ n →
      ∀ L, Grade (n+2) L → Kills (pulled G U) L → Even σ L → L ≠ 0 →
      ∃ x, Root (affine (pulled G U) h) x := by
  obtain ⟨b,hb⟩ := extraction_bound G h
  refine ⟨b,fun n hn U σ hf hs g L hl ha he hz => ?_⟩
  obtain ⟨M,x,m,hx,hne⟩ := g.pure hf hs (L := L) ⟨hl,ha⟩ he hz
  refine ⟨x,chart_root.mpr ⟨hb _ (by omega) M x m.grade hx hne U m.kill,?_⟩⟩
  have eq := DFunLike.congr_fun (hx h) (X h ^ n)
  rw [LinearMap.smul_apply,smul_eq_mul,slice_apply,← pow_succ'] at eq
  exact mul_right_cancel₀ hne (eq.symm.trans (one_mul _).symm)

end SwitchingUES.Tensors
