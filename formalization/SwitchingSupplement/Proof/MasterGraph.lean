module

public import SwitchingSupplement.Proof.Array
public import SwitchingSupplement.Proof.ProductGraph

/-! Uniformity of the shared polynomial edge test and its readout coordinates. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Graph


open SwitchingUES.Supplement.Uniform FeedbackProof FeedbackProof.Eff Registers Scanner Waves

structure Master where
  k : ℕ → ℕ
  sys : ∀ d, System d (k d)
  size : C k
  ports : M fun z : Σ d, Fin (d+1) => ((sys z.1).E z.2).rho
  edge : ∀ {X : Type} [Context X] {d : X → ℕ}, C d →
    ∀ {a b : (x : X) → Waves.Node (k (d x))}, AV a → AV b →
      Test fun x => ((sys (d x)).E 0).F (a x) (b x) = 0

variable {X J : Type} [Context X] {d : X → ℕ}

theorem Master.count (G : Master) (h : C d) : C (fun x => G.k (d x)) := G.size.restrict h.over

theorem Master.port (G : Master) (h : C d) {i : (x : X) → Fin (d x+1)} (hi : M i) :
    M fun x => ((G.sys (d x)).E (i x)).rho :=
  G.ports.restrict (h.over.extend (K := fun n => Fin (n+1)) hi)

theorem poly {F : (J → ℝ) → ℝ} (h : Poly id F) (v : X → J → ℝ)
    (a : ∀ i, Al fun x => v x i) : Al fun x => F (v x) := by
  induction h with
  | var i => exact a i
  | rat q => exact Al.rational q
  | add _ _ u w => exact u.add w
  | mul _ _ u w => exact u.mul w

theorem cPoint (h : C d) : Al fun x => point (d x) := by
  simpa [point] using (Al.ofNat 5).divQ ((C.const (2:ℚ)).qPow (h.natAdd (C.const 3)))

variable [Named J] {a b : (x : X) → Grid J (d x)}

theorem cView (h : AV a) : AV (fun x => view (a x)) :=
  h.get base (Uniform.index.tuple (M.const false)).inr

theorem cMetric (h : C d) (ha : AV a) : Test fun x => metric (a x) := by
  apply (Listed.fin h.natSucc).every
  have v := (cView ha).get (base (I := fun x => Fin (d x+1))) Uniform.index
  have w := ha.get (base (I := fun x => Fin (d x+1))) (Uniform.index.tuple (M.const true)).inr
  exact ((v.pow (C.const 2)).add (w.pow (C.const 2))).eq v

theorem cJoin (T : Tile J) (h : C d) (ha : AV a) (hb : AV b) :
    Test fun x => Scanner.join T.F (view (a x)) (raw (a x)) (raw (b x)) := by
  apply (Listed.fin h.natSucc).exists_
  apply Al.eq _ Al.zero
  apply poly T.rat
  rintro (_|_|_|j|j)
  · exact (cPoint h).via base
  · exact Al.rat ((C.const 1).qDiv ((C.const 2).qPow (Uniform.index (I := fun x => Fin (d x+1))).val))
  · exact (cView ha).get base index
  · exact ha.get base (M.const j).inl
  · exact hb.get base (M.const j).inl

theorem cLink (T : Tile J) (h : C d) (ha : AV a) (hb : AV b) :
    Test fun x => link T (a x) (b x) :=
  (cMetric h ha).and ((cMetric h hb).and
    (((cView ha).eq (cView hb) (.fin h.natSucc)).and (cJoin T h ha hb)))

theorem master : Nonempty Master := by
  obtain ⟨K,⟨inst⟩,⟨T⟩⟩ := tile
  let : Named K := ⟨fun i => (Fintype.equivFin K i).val,
    Fin.val_injective.comp (Fintype.equivFin K).injective⟩
  have hi : C (fun x : ℕ => x) := C.input
  have l : Uniform.Listed (Cells K) :=
    (Listed.fixed K).sum ((Listed.fin hi.natSucc).prod (Listed.fixed Bool))
  obtain ⟨N⟩ := l.number
  choose S r e using fun d => product T (N.e d)
  refine ⟨N.size,S,N.count,?_,?_⟩
  · simp_rw [r]
    exact N.apply base (Uniform.index.tuple (M.const false)).inr
  intro X _ d h a b ha hb
  have w := N.apply (h.over.comp base) (Uniform.index (I := fun x => Cells K (d x)))
  exact (cLink T h (a := fun x => a x ∘ N.e (d x)) (b := fun x => b x ∘ N.e (d x))
    (ha.get base w) (hb.get base w)).congr (fun x => (e _ _ _).symm)

end SwitchingUES.Supplement.Graph
