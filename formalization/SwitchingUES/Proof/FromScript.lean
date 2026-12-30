module

public import SwitchingUES.Proof.ProjectiveLift

/-! From normalized real projective paths to one fixed line with the required lossless predicate. All implications use the same scalar input. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils Set Registers
open Nat.Partrec (Code)

variable {V : Type} [Fintype I] [Fintype J]

structure Script.Encodes (B : Script I J) (E : Equations V) : Prop where
  simple : B.regular
  follows : ∀ v, Control v → B.point v → ¬ Repeats v ∧ ∃ s, E.Path s ∧ B.plays v s
  makes : ∀ s, E.Path s → ∃ v, Control v ∧ B.plays v s

theorem Script.Encodes.realizes {B : Script I J} {E : Equations V} (hb : B.Encodes E) :
    ∃ L : Line, ∀ s ∈ Icc (0:ℝ) 1, L.dynamics s ∧ (¬UES (L.pair s) ↔ E.Path s) := by
  obtain ⟨n,⟨H⟩⟩ := B.lift hb.simple
  let S := H.scalar
  have extract (s v) (hv : Control v) (hf : S.core.Free s v) : ¬ Repeats v ∧ E.Path s := by
    obtain ⟨x,hx⟩ := (S.free_iff _ _).mp hf
    obtain ⟨y,hy,hn⟩ := hx.quiet
    obtain ⟨hp,r,hr,x,y,h⟩ := hb.follows v hv (H.point_of hv hy hn)
    have e := hx.parameter (H.rigid hv h)
    exact ⟨hp,e.symm ▸ hr⟩
  refine ⟨S.core.scheme.line,fun s hs => ⟨S.core.dynamics hs
    (fun v hv hf => (extract s v hv hf).1),?_⟩⟩
  rw [S.core.ues hs]
  constructor
  · rintro ⟨v,hv,hf⟩
    exact (extract s v hv hf).2
  · intro hp
    obtain ⟨v,hv,x,y,h⟩ := hb.makes s hp
    exact ⟨v,hv,(H.rigid hv h).toNormal.free⟩

omit [Fintype I] [Fintype J] in
theorem decode {E : Equations V} (he : ∀ p : Code × ℕ,
    E.Path (midpoint p : ℝ) ↔ ¬ (p.1.eval p.2).Dom)
    {L : Line} (hl : ∀ s ∈ Icc (0:ℝ) 1, L.dynamics s ∧ (¬UES (L.pair s) ↔ E.Path s)) :
    L.reduction := by
  apply L.reduction_of (fun _ hs => (hl _ hs).1)
  intro p
  obtain ⟨a,b,_⟩ := legalMidpoint p
  have h : (midpoint p : ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast a.le,by exact_mod_cast b.le⟩
  exact not_iff_not.mp ((he p).symm.trans (hl _ h).2.symm)

end SwitchingUES.Tensors
