module

public import SwitchingUES.Proof.Instance

/-!
# Uniform exponential stability under arbitrary measurable switching

Theorem A of the frozen paper. The reviewed definitions are in
`SwitchingUES.Proof.Model`. The proof develops the two general algorithms,
constructs one fixed line from the polynomial path predicate and applies
the same reduction to both binary input formats.
-/

@[expose] public noncomputable section

open Set

namespace SwitchingUES

/-- Theorem A, pp. 1–2. The same line realizes the reductions, all three
completeness claims and every real-parameter dynamical assertion. -/
theorem theoremA :
    UniformComputation ∧ Classification Input.bits id ∧
    ∃ L : Line,
      (∀ q : ℚ, (L.input q).real = L.pair (q : ℝ)) ∧
      Classification (fun q : {q : ℚ // InteriorDyadic q} => ratBits q.val)
        (fun q => L.input q.val) ∧
      L.reduction ∧ ∀ s ∈ Icc (0 : ℝ) 1, L.dynamics s := by
  obtain ⟨L,hr,hd⟩ := Registers.fixed_line
  obtain ⟨allInputs,onLine⟩ := L.classifications hr
  exact ⟨uniformComputation,allInputs,L,realization L,onLine,hr,hd⟩

end SwitchingUES
