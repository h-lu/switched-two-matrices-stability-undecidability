module

public import SwitchingSupplement.Proof.Windows

/-! Uniformly true weak comparisons and simultaneous robust failures, including cube endpoints. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers FeedbackProof FeedbackProof.Eff Computable

def Match (b : Bool) (c s x : ℝ) :=
  11*c/16 ≤ x ∧ x ≤ 15*c/16 ∧ if b then x ≤ level c s else level c s ≤ x

def Guard {p : ℕ} (s : Point p) (b : Bool) (x : I) :=
  ∃ i : Fin p, Match b (width i) (s i) x.val

abbrev Test := Atom × List Bool

def Works (t : Test) :=
  let a := t.1
  let w := t.2
  11*width a.1/16 ≤ endpoint w 0 ∧ endpoint w 1 ≤ 15*width a.1/16 ∧
    if a.2.1 then endpoint w 1 ≤ limit a.1 a.2.2 else limit a.1 a.2.2 ≤ endpoint w 0

variable {p : ℕ} {s : Point p} {a : Atom} {w : List Bool}

theorem works_iff : Works (a,w) ↔
    11*(width a.1:ℝ)/16 ≤ (endpoint w 0:ℝ) ∧ (endpoint w 1:ℝ) ≤ 15*(width a.1:ℝ)/16 ∧
    if a.2.1 then (endpoint w 1:ℝ) ≤ level (width a.1) a.2.2
    else level (width a.1) a.2.2 ≤ (endpoint w 0:ℝ) := by
  obtain ⟨i,b,q⟩ := a
  cases b <;> simp only [Works,level,limit,ite_true,ite_false,Bool.false_eq_true] <;>
    norm_cast

theorem guaranteed (h : Holds s a) (hw : Works (a,w)) (x : I) :
    Guard s a.2.1 (loadBits w x) := by
  obtain ⟨i,hi,hs⟩ := h
  obtain ⟨u,v,hq⟩ := works_iff.mp hw
  obtain ⟨l,r⟩ := loaded w x
  refine ⟨i,?_⟩
  rw [hi]
  refine ⟨u.trans l,r.trans v,?_⟩
  unfold level at *
  have hp := width_pos a.1
  cases hb : a.2.1 <;> simp [hb] at hq hs ⊢ <;> nlinarith

theorem failed {i : Fin p} (h : ¬Holds s a) (hi : i.val = a.1) (hs : s ∈ cube p) :
    ∃ w, Works (a,w) ∧ ∀ x, ¬Guard s a.2.1 (loadBits w x) := by
  obtain ⟨j,b,q⟩ := a
  change i.val = j at hi
  subst j
  have hu : (width i:ℝ) ≤ 1 := width_le i
  have hl : 0 < (width i:ℝ) := width_pos i
  let c := (width i:ℝ)
  have ht : 11*c/16 < level c (s i) ∧ level c (s i) < 15*c/16 := by
    have h₁ : 0 ≤ s i := hs.1 i
    have h₂ : s i ≤ 1 := hs.2 i
    unfold level c
    constructor <;> nlinarith
  have h₀ : 0 ≤ 11*c/16 := by unfold c; positivity
  have h₁ : 15*c/16 ≤ 1 := by unfold c; linarith
  have hz : (if b then (q:ℝ) ≤ s i else s i ≤ (q:ℝ)) → False :=
    fun u => h ⟨i,rfl,u⟩
  suffices ∃ w, 11*c/16 ≤ (endpoint w 0:ℝ) ∧ (endpoint w 1:ℝ) ≤ 15*c/16 ∧
      (if b then (endpoint w 1:ℝ) ≤ level c q ∧ level c (s i) < (endpoint w 0:ℝ)
       else level c q ≤ (endpoint w 0:ℝ) ∧ (endpoint w 1:ℝ) < level c (s i)) by
    obtain ⟨w,l,r,u⟩ := this
    refine ⟨w,works_iff.mpr ⟨l,r,?_⟩,fun x => ?_⟩
    · cases b <;> exact u.1
    rintro ⟨j,hj⟩
    have e : j = i := Fin.ext (lane_unique (x := (loadBits w x).val) ⟨hj.1,hj.2.1⟩
      ⟨l.trans (loaded w x).1,(loaded w x).2.trans r⟩)
    subst j
    cases b
    · exact (u.2.not_ge ((show level c (s i) ≤ _ from hj.2.2).trans (loaded w x).2))
    · exact (u.2.not_ge ((loaded w x).1.trans hj.2.2))
  cases b
  · have hj : level c q < level c (s i) := by
      have hq : (q:ℝ) < s i := lt_of_not_ge hz
      unfold level c; nlinarith
    obtain ⟨w,l,r⟩ := narrow (h₀.trans (le_max_left _ (level c q)))
      (ht.2.le.trans h₁) (max_lt ht.1 hj)
    exact ⟨w,(max_lt_iff.mp l).1.le,(r.trans ht.2).le,(max_lt_iff.mp l).2.le,r⟩
  have hj : level c (s i) < level c q := by
    have hq : s i < (q:ℝ) := lt_of_not_ge hz
    unfold level c; nlinarith
  obtain ⟨w,l,r⟩ := narrow (h₀.trans ht.1.le)
    ((min_le_left _ (level c q)).trans h₁) (lt_min ht.2 hj)
  exact ⟨w,(ht.1.trans l).le,(lt_min_iff.mp r).1.le,(lt_min_iff.mp r).2.le,l⟩

end SwitchingUES.Supplement.Scanner
