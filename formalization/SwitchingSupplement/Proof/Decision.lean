module

public import SwitchingSupplement.Proof.Search
public import SwitchingUES.Solution

/-! Deciding the legal single-matrix language and proving the two-mode obstruction. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Single

open FeedbackProof FeedbackProof.Eff Computable

theorem complement_iff (a : Input) (h : a.modes = 1) :
    ¬ UES a.real ↔ 0 < inputGrowth a ∨ ∃ V, blockTest a.raw V := by
  simp only [blockTest_spec]
  obtain ⟨m,n,hm,hn,D⟩ := a
  change m = 1 at h
  subst m
  let : NeZero n := ⟨hn.ne'⟩
  let M := (D 0).map fun r => (r : ℝ)
  let a : Input := ⟨1,n,hm,hn,D⟩
  have e : a.real = alone M := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  change ¬ UES a.real ↔ 0 < growth a.real ∨ ∃ V, stationary (D 0) (unpackRows n V)
  rw [e, single_growth]
  constructor
  · intro f
    by_cases hp : 0 < abscissa M
    · exact .inl hp
    rw [ues_iff,single_growth] at f
    obtain ⟨z,hz,he⟩ := (abscissa_max M).1
    obtain ⟨X,hX⟩ := imaginary (M := D 0) hz (he.trans (le_antisymm (le_of_not_gt hp)
      (le_of_not_gt f)))
    exact .inr ⟨rowsOf X, by rw [unRows]; exact hX⟩
  rintro (hpos|⟨V,hV⟩)
  · rw [ues_iff,single_growth]
    exact hpos.asymm
  exact stationary_obstructs hV

theorem legal : ComputablePred (fun b : Bits => ∃ a : Input, a.bits = b ∧ a.modes = 1) := by
  refine (Eff.and validInput (Eff.eq (fst.comp compDecodeRaw) (const 1))).of_eq fun b => ?_
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨a,rfl,by simpa [Input.raw] using h⟩
  rintro ⟨a,rfl,h⟩
  exact ⟨⟨a,rfl⟩,by simpa [Input.raw] using h⟩

theorem decidable_language :
    ComputablePred (fun b : Bits => ∃ a : Input, a.bits = b ∧ a.modes = 1 ∧ UES a.real) := by
  have neg : REPred fun b => inputGrowth (decodeInput b) < 0 := by
    simpa using full_re (effective_growth.2.atQ Computable.id (fun _ _ => trivial) (const 0))
  have pos : REPred fun b => 0 < inputGrowth (decodeInput b) := by
    simpa using full_re (effective_growth.1.atQ Computable.id (fun _ _ => trivial) (const 0))
  rw [ComputablePred.computable_iff_re_compl_re']
  constructor
  · refine (re_inter legal.to_re neg).of_eq fun b => ?_
    constructor
    · rintro ⟨⟨a,rfl,hm⟩,ha⟩
      rw [decode_bits] at ha
      exact ⟨a,rfl,hm,(input_spec a).2.mpr ha⟩
    rintro ⟨a,rfl,hm,ha⟩
    exact ⟨⟨a,rfl,hm⟩,by simpa using (input_spec a).2.mp ha⟩
  refine (re_union legal.not.to_re (re_union pos obstruction_re)).of_eq fun b => ?_
  constructor
  · rintro (h|h) ⟨a,rfl,hm,ha⟩
    · exact h ⟨a,rfl,hm⟩
    rw [decode_bits] at h
    exact (complement_iff a hm).mpr h ha
  intro h
  by_cases h' : ∃ a : Input, a.bits = b ∧ a.modes = 1
  · obtain ⟨a,rfl,hm⟩ := h'
    right
    rw [decode_bits]
    exact (complement_iff a hm).mp fun ha => h ⟨a,rfl,hm,ha⟩
  exact .inl h'

theorem decides : DecidesUES 1 := by
  obtain ⟨d,c⟩ := decidable_language
  refine ⟨_,c,fun a ha => ?_⟩
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u,e,_,hu⟩
    have : u = a := by simpa using congrArg decodeInput e
    exact this ▸ hu
  exact fun h => ⟨a,rfl,ha,h⟩

theorem two_impossible : ¬ DecidesUES 2 := by
  rintro ⟨f,c,h⟩
  obtain ⟨_,_,L,hr,_,r,_⟩ := SwitchingUES.theoremA
  apply ComputablePred.halting_problem 0
  refine (of_bool (c.comp (r.2.1.comp (Computable.id.pair (const 0))))).of_eq fun i => ?_
  rw [h _ rfl,hr]
  exact (r.2.2 (i,0)).2.1.symm

theorem least : IsLeast {m : ℕ | 0 < m ∧ ¬ DecidesUES m} 2 := by
  refine ⟨⟨by decide,two_impossible⟩,?_⟩
  rintro m ⟨h,hd⟩
  by_contra e
  have : m = 1 := by omega
  subst m
  exact hd decides

end SwitchingUES.Supplement.Single
