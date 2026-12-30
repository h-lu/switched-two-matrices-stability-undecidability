module

public import SwitchingSupplement.Proof.LieHub

/-! Observability fills the original coordinates. Reindexing then gives full generation for the limiting pair. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

variable {t : Z O → ℝ} {L : Sub (Full I O)} {S : Body I O}

theorem original_space (s : (initial S).transpose = -initial S)
    (h : Observed S) (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) :
    (available L aux).comap (extend O) = ⊤ := by
  apply h
  · exact get_outputs a d b
  intro x hx
  have z : (drift S).transpose.mulVec (embed x) = - (drift S).mulVec (embed x) := by
    rw [drift_T_on,drift_on,s,Matrix.neg_mulVec]
    exact (extend O).map_neg _
  have k := carry (get_drift a d b) (aux_zero S).1 (aux_zero S).2
    (show embed x ∈ available L aux from hx) z
  change embed ((initial S).transpose.mulVec x) ∈ available L aux
  rw [← drift_T_on,z]
  exact (available _ _).neg_mem k

theorem reached (s : (initial S).transpose = -initial S)
    (h : Observed S) (a : Tunes t) (d : spin I t ∈ L) (b : base S ∈ L) : L = ⊤ := by
  apply full_of_available (a := aux) _ (get_drift a d b) (nonzero_trace S s)
  rintro (i|⟨⟩|⟨⟩|⟨j,_|_⟩) ne
  · have r : pin i ∈ (available L aux).comap (extend O) := by
      rw [original_space s h a d b]; trivial
    rw [Submodule.mem_comap,extend_pin] at r
    exact r
  · exact (ne rfl).elim
  · exact get_hub a d b
  · exact all_f a d b j
  exact all_g a d b j

variable {n : ℕ} (e : Full I O ≃ Fin n)

theorem limit (s : (initial S).transpose = -initial S) (h : Observed S) (a : Tunes t) :
    Generates (LieTest.both (Matrix.reindex e e (base S)) (Matrix.reindex e e (spin I t))) := by
  apply LieTest.sufficient
  intro P b d
  let f := Matrix.reindexLieEquiv (R := ℝ) e
  have u : LieSubalgebra.comap f.toLieHom P = ⊤ := reached s h a d b
  apply eq_top_iff.mpr
  intro M _
  obtain ⟨x,rfl⟩ := f.surjective M
  exact (LieSubalgebra.mem_comap f.toLieHom P).mp (by rw [u]; trivial)

end SwitchingUES.Supplement.Tag
