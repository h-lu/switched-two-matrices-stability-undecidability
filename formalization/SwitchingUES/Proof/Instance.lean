module

public import SwitchingUES.Proof.Encode

/-! Reindex the actual polynomial graph for the pulse bank and choose the fixed rational pair once, before instantiating any input. -/

@[expose] public noncomputable section

open Set
namespace SwitchingUES.Registers

variable {J K : Type}

namespace Equations

def reindex (E : Equations J) (e : J ≃ K) : Equations K where
  F x y := E.F (x ∘ e) (y ∘ e)
  polynomial := E.polynomial.subst (U := both K) (fun t => (t.1 ∘ e, t.2 ∘ e)) (by
    rintro (j|j)
    · exact Poly.var (V := both K) (.inl (e j))
    · exact Poly.var (V := both K) (.inr (e j)))
  rho := e E.rho
  bounds := by
    intro x y h
    obtain ⟨u,v⟩ := E.bounds h
    constructor
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact u j
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact v j
  parameter := fun h => E.parameter h
  acyclic := by
    intro f hf i j he
    exact E.acyclic (fun m => f m ∘ e) hf (congrArg (fun x => x ∘ e) he)

theorem path_iff (E : Equations J) (e : J ≃ K) (s : ℝ) :
    (E.reindex e).Path s ↔ E.Path s := by
  constructor
  · rintro ⟨f,h,g⟩
    exact ⟨fun i => f i ∘ e,h,g⟩
  · rintro ⟨f,h,g⟩
    have he (i) : (f i ∘ e.symm) ∘ e = f i := by ext; simp
    refine ⟨fun i => f i ∘ e.symm,fun i => ?_,fun i => ?_⟩
    · change E.F ((f i ∘ e.symm) ∘ e) ((f (i+1) ∘ e.symm) ∘ e) = 0
      rw [he,he,h]
    · simp [reindex,g]

end Equations

theorem fixed_line : ∃ L : Line, L.reduction ∧ ∀ s ∈ Icc (0:ℝ) 1, L.dynamics s := by
  obtain ⟨J,inst,E,hE⟩ := polynomial_reduction
  let e := Fintype.equivFin J
  obtain ⟨L,hL⟩ := Waves.Setup.line (E.reindex e)
  exact ⟨L,Tensors.decode (fun p => (E.path_iff e _).trans (hE p)) hL,
    fun s hs => (hL s hs).1⟩

end SwitchingUES.Registers
