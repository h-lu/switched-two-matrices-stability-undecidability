module

public import SwitchingSupplement.Proof.Decision

/-! The midpoint reduction rules out computable gap bounds and bounded exclusion tests. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Cutoff


open Nat.Partrec (Code)
open FeedbackProof FeedbackProof.Eff Computable

variable {L : Line}

def center (c : Code) := midpoint (c,0)

theorem cCenter : Computable center := cMidpoint.comp (Computable.id.pair (const 0))

theorem not_re : ¬ REPred fun c : Code => ¬(c.eval 0).Dom := by
  intro h
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨(Code.eval_part.comp Computable.id (const 0)).dom_re,h⟩)

theorem stable (h : LineOfA L) (c : Code) (ha : (c.eval 0).Dom) :
    StableInput L (center c) :=
  ⟨(h.2.2.1.2.2 (c,0)).1,(h.2.2.1.2.2 (c,0)).2.1.mp ha⟩

theorem zero (h : LineOfA L) (c : Code) (ha : ¬ (c.eval 0).Dom) :
    HasExponent (L.pair (center c : ℝ)) 0 :=
  (h.2.2.1.2.2 (c,0)).2.2.1.mp ha

theorem unbounded (h : LineOfA L) {V : ℚ → Set ℕ}
    (ex : ∀ q, StableInput L q → (V q).Nonempty)
    (P : Code × ℕ → Prop) (r : REPred P)
    (yes : ∀ c : Code, ¬ (c.eval 0).Dom → ∀ n, P (c,n))
    (no : ∀ c n, P (c,n) → ∀ k ∈ V (center c), n < k) :
    NoUpperBound L V := by
  have le : ∀ q, StableInput L q → IsLeast (V q) (sInf (V q)) :=
    fun q a => ⟨Nat.sInf_mem (ex q a),fun _ => Nat.sInf_le⟩
  refine ⟨fun q a => ⟨_,le q a⟩,?_⟩
  intro f hf
  by_contra nh
  apply not_re
  refine (re_pull r (Computable.id.pair
    (hf.comp (list_length.comp (compRatBits.comp cCenter))))).of_eq fun c => ?_
  refine ⟨fun z ha => ?_, fun z => yes c z _⟩
  have a := stable h c ha
  exact nh ⟨_,a,_,le _ a,no c _ z _ (le _ a).1⟩

theorem noGap (h : LineOfA L) : NoGapBound L := by
  rintro ⟨g,⟨f,hf,happrox⟩,hg,hbound⟩
  let l := fun c => (ratBits (center c)).length
  let q := fun z : Code × ℕ => (readQ (f (l z.1,z.2))).1
  have cl : Computable l := list_length.comp (compRatBits.comp cCenter)
  have cq : Computable q :=
    fst.comp (compReadQ.comp (hf.comp ((cl.comp fst).pair snd)))
  have hq (c : Code) (k : ℕ) : |(q (c,k) : ℝ) - g (l c)| ≤ (1/2 : ℝ)^k := by
    obtain ⟨a,e,b⟩ := happrox (l c) k
    have eq : readQ (ratBits a) = (a,[]) := by simpa using read_q a []
    simpa only [q,e,eq] using b
  have cb : Computable fun c => (L.input (center c)).bits :=
    h.2.2.1.2.1.comp (Computable.id.pair (const 0))
  have lo : REPred fun z : Code × ℕ => (((1/2 : ℚ)^z.2 - q z : ℚ) : ℝ) <
      inputGrowth (decodeInput (L.input (center z.1)).bits) :=
    full_re (effective_growth.1.atQ (cb.comp fst) (fun _ _ => trivial)
      (qSub (qPow (const (1/2 : ℚ)) snd) cq))
  apply not_re
  refine (re_exists lo).of_eq fun c => ?_
  have spec := (input_spec (L.input (center c))).1
  rw [h.1] at spec
  simp only [decode_bits,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  constructor
  · rintro ⟨k,hk⟩ ha
    obtain ⟨r,hr,hg'⟩ := hbound _ (stable h c ha)
    rw [← spec.unique hr] at hg'
    change g (l c) ≤ _ at hg'
    linarith [(abs_le.mp (hq c k)).2]
  intro ha
  rw [spec.unique (zero h c ha)]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos (hg (l c))) (show (1/2:ℝ) < 1 by norm_num)
  exact ⟨k, by linarith [(abs_le.mp (hq c k)).1]⟩

end SwitchingUES.Supplement.Cutoff
