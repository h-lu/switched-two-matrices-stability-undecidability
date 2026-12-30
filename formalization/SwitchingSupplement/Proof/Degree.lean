module

public import SwitchingSupplement.Proof.DecideCert

/-! Absence of a total computable upper bound on the least certificate degree. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Cutoff


open Nat.Partrec (Code)
open FeedbackProof FeedbackProof.Eff Computable

theorem noDegree {L : Line} (h : LineOfA L) : NoUpperBound L (degrees L) := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  let P := fun z : Code × ℕ => ∀ k ∈ List.range (z.2+1), k ∉ degrees L (center z.1)
  have a : Computable fun w : (Code × ℕ) × ℕ => (center w.1.1,w.2) :=
    (cCenter.comp (fst.comp fst)).pair snd
  have b := pull (PolyLyap.line_decision L).not a
  have l : Computable fun z : Code × ℕ => List.range (z.2+1) := listRange (natAdd snd (const 1))
  have test : ComputablePred P :=
    all_mem l (r := fun (z : Code × ℕ) (k : ℕ) => k ∉ degrees L (center z.1)) b
  refine unbounded h (fun _ a => PolyLyap.exists_certificate a.2) P test.to_re ?_ ?_
  · intro c e n k _ hk
    have hq := unitInterval (h.2.2.1.2.2 (c,0)).1
    have hc : (L.quad _ hq).Contractive (L.pair (center c:ℝ)) := (h.2.2.2 _ hq).2.2.1
    exact PolyLyap.excludes_contact hk (Quad.contact_of_failure hc
      (fun hu => e ((h.2.2.1.2.2 (c,0)).2.1.mpr hu)))
  intro c n hn k hk
  exact lt_of_not_ge fun e => hn k (List.mem_range.mpr (Nat.lt_succ_of_le e)) hk

end SwitchingUES.Supplement.Cutoff
