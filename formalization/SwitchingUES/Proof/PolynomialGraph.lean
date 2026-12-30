module

public import SwitchingUES.Proof.Companions

/-! Single bounded polynomial graph for the reduction, with no repeated vertices for any parameter. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


variable {u : Prog} {K : Type} [Fintype K]

private theorem good_alg {X J : Type} {V : X → J → ℝ} (f : X → Vertex K)
    (h : ∀ i, Poly V (fun x => f x i)) : Algebraic V (fun x => good (f x)) := by
  unfold good
  exact (Algebraic.eq (((h _).sq).add (h _).sq) Poly.one).and
    (Algebraic.all (fun i => Algebraic.eq (((h _).sq).add (h _).sq) (h _)))

theorem Certificate.alg (C : Certificate u K) :
    Algebraic (both (Full K)) (Function.uncurry C.edge) := by
  let V := both (Full K)
  have a (i : Full K) : Poly V (fun p => p.1 i) := Poly.var (V := V) (.inl i)
  have b (i : Full K) : Poly V (fun p => p.2 i) := Poly.var (V := V) (.inr i)
  apply (good_alg Prod.fst a).and
  apply (good_alg Prod.snd b).and
  apply (Algebraic.eq (a slot) (b slot)).and
  apply Algebraic.and
  · change Algebraic V (fun p => spin p.2 = turn (spin p.1))
    have h₁ : Poly V (fun p => (turn (spin p.1)).1) := by
      simpa [turn,spin] using (((Poly.rat 3).mul (a (.inr (.inr false)))).sub
        ((Poly.rat 4).mul (a (.inr (.inr true))))).div 5
    have h₂ : Poly V (fun p => (turn (spin p.1)).2) := by
      simpa [turn,spin] using (((Poly.rat 4).mul (a (.inr (.inr false)))).add
        ((Poly.rat 3).mul (a (.inr (.inr true))))).div 5
    exact ((Algebraic.eq (b (.inr (.inr false))) h₁).and
      (Algebraic.eq (b (.inr (.inr true))) h₂)).congr (fun _ => ⟨fun ⟨e,f⟩ => Prod.ext e f, fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩)
  · apply Algebraic.eq _ Poly.zero
    apply C.rat.subst (U := V) (fun p => readEdge p.1 p.2)
    rintro ((_|i|i)|i)
    · exact a slot
    · exact a _
    · exact b _
    · exact b _

theorem Certificate.equations (C : Certificate u K) :
    ∃ E : Equations (Full K), ∀ s : I, E.Path s.val ↔ Endless (links u s) := by
  obtain ⟨F,hF,h⟩ := C.alg
  have spec (a b) : C.edge a b ↔ F (a,b) = 0 := h (a,b)
  let E : Equations (Full K) := {
    F := Function.curry F
    polynomial := hF
    rho := slot
    bounds := fun {a b} he =>
      let h := (spec a b).2 he
      ⟨h.1.bound,h.2.1.bound⟩
    parameter := fun {a b} he =>
      let h := (spec a b).2 he
      ⟨h.1.unit _,h.2.2.1⟩
    acyclic := by
      intro f hf
      have h (n) := (spec _ _).2 (hf n)
      have inj := clock_inj (fun n => spin (f n)) (fun n => (h n).1.1)
        (fun n => (h n).2.2.2.1)
      exact fun _ _ e => inj (congrArg spin e) }
  refine ⟨E, fun s => ?_⟩
  rw [← C.infinite]
  exact exists_congr fun f => and_congr
    (forall_congr' fun _ => (spec _ _).symm) Iff.rfl

theorem polynomial_reduction :
    ∃ (J : Type) (_ : Fintype J) (E : Equations J), ∀ p : Code × ℕ,
      E.Path (midpoint p : ℝ) ↔ ¬ (p.1.eval p.2).Dom := by
  obtain ⟨m,hm⟩ := graph_reduction
  obtain ⟨K,⟨inst⟩,⟨C⟩⟩ := certificate m
  obtain ⟨E,hE⟩ := C.equations
  refine ⟨_,inferInstance,E,fun p => ?_⟩
  have hs : (midpoint p : ℝ) ∈ I := by
    obtain ⟨h₁,h₂,_⟩ := legalMidpoint p
    exact ⟨by exact_mod_cast h₁.le,by exact_mod_cast h₂.le⟩
  exact (hE ⟨_,hs⟩).trans ((coded_path _ _).trans (hm p))

end SwitchingUES.Registers
