module

public import SwitchingUES.Proof.Decisions
public import SwitchingUES.Proof.Languages

/-! Uniform computation for all orders and all numbers of modes. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Computable FeedbackProof.Eff
open Nat.Partrec (Code)

private theorem search_certificates (P : Raw → ℚ → ℕ → ℕ → ℚ → Prop)
    (h : ∀ {X : Type} [Primcodable X] {r : X → Raw} {q : X → ℚ} {N k : X → ℕ} {z : X → ℚ},
      Computable r → Computable q → Computable N → Computable k → Computable z →
        Semi (fun _ => True) (fun x => P (r x) (q x) (N x) (k x) (z x))) :
    Semi (fun _ => True) (fun x : Bits × ℚ =>
      ∃ N k z, P (decodeInput x.1).raw x.2 N k z) := by
  refine semi_exists (X := Bits × ℚ) (r := fun x N => ∃ k z, P (decodeInput x.1).raw x.2 N k z) ?_
  refine semi_exists (X := (Bits × ℚ) × ℕ) (r := fun x k =>
    ∃ z, P (decodeInput x.1.1).raw x.1.2 x.2 k z) ?_
  refine semi_Q (X := ((Bits × ℚ) × ℕ) × ℕ) (r := fun x z =>
    P (decodeInput x.1.1.1).raw x.1.1.2 x.1.2 x.2 z) ?_
  exact h (compDecodeRaw.comp (fst.comp (fst.comp (fst.comp fst))))
    (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd

theorem effective_growth :
    Both (fun _ => True) (fun b => inputGrowth (decodeInput b)) :=
  ⟨(search_certificates below (fun hr hq hN hk hz => semi_below hr hq hN hk hz)).iff
      fun _ _ => (below_correct _ _).symm,
    (search_certificates above (fun hr hq hN hk hz => semi_above hr hq hN hk hz)).iff
      fun _ _ => (above_correct _ _).symm⟩

/-- The full first conjunct of the reviewed theorem. -/
theorem uniformComputation : UniformComputation :=
  uniform_of_cuts input_spec effective_growth

theorem Line.classifications (L : Line) (h : L.reduction) :
    Classification Input.bits id ∧
    Classification (fun q : {q : ℚ // InteriorDyadic q} => ratBits q.val)
      (fun q => L.input q.val) :=
  ⟨classify_all L h input_spec effective_growth, classify_line L h input_spec effective_growth⟩

end SwitchingUES
