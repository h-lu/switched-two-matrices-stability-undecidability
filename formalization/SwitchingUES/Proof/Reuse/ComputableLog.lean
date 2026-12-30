/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/ComputableLog.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies and retained the needed computational rules. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.Semi
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Two-sided precision from strict cuts and semidecisions for the exponential

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

def tolerance (n : ℕ) : ℚ := (2:ℚ)⁻¹ ^ n

@[fun_prop] theorem ctolerance : Computable tolerance :=
  qPow (const _) Computable.id

theorem tolerance_cast (n : ℕ) : (tolerance n:ℝ) = (2:ℝ)⁻¹^n := by simp [tolerance]

theorem Both.approx (h : Both D v) : approximable D v := by
  let c (t : (X × ℕ) × ℕ) := rat t.2
  let e (t : (X × ℕ) × ℕ) := tolerance t.1.2
  have l : Semi (fun t : (X × ℕ) × ℕ => D t.1.1)
      (fun t => ((c t - e t:ℚ):ℝ) < v t.1.1) :=
    h.1.atQ (fst.comp fst) (fun _ => id) (qSub (comp_rat.comp snd)
      (ctolerance.comp (snd.comp fst)))
  have u : Semi (fun t : (X × ℕ) × ℕ => D t.1.1)
      (fun t => v t.1.1 < ((c t + e t:ℚ):ℝ)) :=
    h.2.atQ (fst.comp fst) (fun _ => id) (qAdd (comp_rat.comp snd)
      (ctolerance.comp (snd.comp fst)))
  obtain ⟨s,b,hs⟩ := l.and u
  obtain ⟨g,cg,dom,ok⟩ := search b
  refine ⟨g,cg,fun x hx n => ?_⟩
  have hit : ∃ i, s ((x,n),i) := by
    obtain ⟨q,a,b⟩ := exists_rat_btwn
      (show v x < v x + (2:ℝ)⁻¹ ^ n by exact lt_add_of_pos_right _ (by positivity))
    refine ⟨pack q,(hs _ hx).mpr ?_⟩
    simp only [c,e,pack_spec,Rat.cast_sub,Rat.cast_add,tolerance_cast]
    constructor <;> linarith
  obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp ((dom _).mpr hit)
  have r := (hs _ hx).mp (ok _ _ hi)
  simp only [c,e,Rat.cast_sub,Rat.cast_add,tolerance_cast] at r
  exact ⟨i,hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem below_exp (a b : ℚ) :
    (b:ℝ) < exp a ↔ ∃ n : ℕ, -(n:ℚ) ≤ a ∧ b < (1+a/(n:ℚ))^n := by
  constructor
  · intro lt
    obtain ⟨n,p,h⟩ := ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (- (a:ℝ)))).and
      ((Real.tendsto_one_add_div_pow_exp (a:ℝ)).eventually (lt_mem_nhds lt))).exists
    refine ⟨n,neg_le.mp ?_,?_⟩
    · exact_mod_cast p
    exact_mod_cast h
  rintro ⟨n,h,b⟩
  have p : -(n:ℝ) ≤ a := by exact_mod_cast h
  apply lt_of_lt_of_le _ (Real.one_add_div_pow_le_exp p)
  exact_mod_cast b

theorem cbelow_exp (ca : Computable a) (cb : Computable b) :
    REPred fun x => (b x:ℝ) < exp (a x) := by
  simp only [below_exp]
  apply re_ex (R := fun t : X × ℕ =>
    -(t.2:ℚ) ≤ a t.1 ∧ b t.1 < (1+a t.1/(t.2:ℚ))^t.2)
  exact Eff.and (qLe (qNeg (qNat snd)) (ca.comp fst)) (qLt (cb.comp fst)
    (qPow (qAdd (const 1) (qDiv (ca.comp fst) (qNat snd))) snd))

theorem above_exp (a b : ℚ) :
    exp (a:ℝ) < b ↔ 0 < b ∧ ((b⁻¹:ℚ):ℝ) < exp (-a:ℚ) := by
  rw [Rat.cast_inv,Rat.cast_neg,Real.exp_neg]
  by_cases p : 0 < b
  · rw [and_iff_right p,inv_lt_inv₀ (by exact_mod_cast p) (Real.exp_pos _)]
  have l : (b:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt p
  simp [p,not_lt.mpr (l.trans (Real.exp_pos _).le)]

theorem exp_both (ca : Computable a) : Both D fun x => exp (a x) := by
  refine ⟨semi_of_re (cbelow_exp (ca.comp fst) snd),?_⟩
  exact (semi_of_re (re_inter (qLt (const 0) snd).to_re
    (cbelow_exp (qNeg (ca.comp fst)) (qInv snd)))).iff fun _ _ => (above_exp _ _).symm

end Eff
end FeedbackProof
end
