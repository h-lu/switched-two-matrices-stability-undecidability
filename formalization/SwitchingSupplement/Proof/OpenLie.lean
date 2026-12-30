module

public import SwitchingSupplement.Proof.LieTest

/-! Openness of full Lie generation and a uniform choice of large endpoint rotations on a compact cube. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.LieTest


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

variable {n p : ℕ}

abbrev span (A : Family 2 n) := LieSubalgebra.lieSpan ℝ (Mat n ℝ) (range A)

theorem sufficient {A : Family 2 n}
    (h : ∀ L : LieSubalgebra ℝ (Mat n ℝ), A 0 ∈ L → A 1 ∈ L → L = ⊤) : Generates A :=
  h (span A) (LieSubalgebra.subset_lieSpan (mem_range_self _))
    (LieSubalgebra.subset_lieSpan (mem_range_self _))

theorem deformed {A : Family 2 n} (M : Mat n ℝ) (h : M ∈ span A) :
    ∃ f : Family 2 n → Mat n ℝ, Continuous f ∧ f A = M ∧ ∀ B, f B ∈ span B := by
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨fun B => B i,continuous_apply i,rfl,
      fun B => LieSubalgebra.subset_lieSpan (mem_range_self _)⟩
  | zero => exact ⟨fun _ => 0,continuous_const,rfl,fun B => (span B).zero_mem⟩
  | add x y _ _ a b =>
    obtain ⟨f,hf,rfl,u⟩ := a
    obtain ⟨g,hg,rfl,v⟩ := b
    exact ⟨_,hf.add hg,rfl,fun B => (span B).add_mem (u B) (v B)⟩
  | smul r x _ a =>
    obtain ⟨f,hf,rfl,u⟩ := a
    exact ⟨fun B => r • f B,by fun_prop,rfl,fun B => (span B).smul_mem r (u B)⟩
  | lie x y _ _ a b =>
    obtain ⟨f,hf,rfl,u⟩ := a
    obtain ⟨g,hg,rfl,v⟩ := b
    exact ⟨_,(hf.matrix_mul hg).sub (hg.matrix_mul hf),rfl,
      fun B => (span B).lie_mem (u B) (v B)⟩

theorem isOpen [NeZero n] : IsOpen {A : Family 2 n | Generates A} := by
  rw [isOpen_iff_mem_nhds]
  intro A h
  change span A = ⊤ at h
  let b := Module.finBasis ℝ (Mat n ℝ)
  let k := Module.finrank ℝ (Mat n ℝ)
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  choose f c e u using fun i => deformed (b i) (A := A) (by rw [h]; trivial)
  let F (B : Family 2 n) := fun i => f i B
  have cont : Continuous F := continuous_pi c
  have g : LinearIndependent ℝ (F A) := by
    rw [show F A = b from funext e]
    exact b.linearIndependent
  have a := cont.continuousAt (x := A)
  filter_upwards [a.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds g)] with B hb
  change LinearIndependent ℝ (F B) at hb
  change span B = ⊤
  apply (span B).toSubmodule_eq_top.mp
  apply eq_top_iff.mpr
  rw [← hb.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)]
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact u i B)

def both (A D : Mat n ℝ) : Family 2 n := fun i => if i = 0 then A else D

theorem large [NeZero n] {A D : Mat n ℝ} {C : Point p → Mat n ℝ}
    (c : Continuous C) (h : Generates (both A D)) :
    ∃ m : ℕ, ∀ s ∈ cube p, Generates (both A (C s + (m:ℝ) • D)) := by
  let F (z : ℝ × Point p) := both A (D + z.1 • C z.2)
  have g : Continuous F := continuous_pi fun i => by
    by_cases a : i = 0
    · simp only [F,both,a,ite_true]; exact continuous_const
    simp only [F,both,a,ite_false]; exact continuous_const.add (continuous_fst.smul (c.comp continuous_snd))
  have lim : ∀ᶠ r in 𝓝 (0:ℝ), ∀ s ∈ cube p, Generates (F (r,s)) := by
    apply (show IsCompact (cube p) from isCompact_Icc).eventually_forall_of_forall_eventually
    intro s _
    apply (isOpen.preimage g).eventually_mem
    simpa [F] using h
  have t : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨m,hm,m₀⟩ := ((t.eventually lim).and (eventually_gt_atTop (0:ℕ))).exists
  refine ⟨m,fun s hs => sufficient ?_⟩
  intro L a b
  have le : span (F ((m:ℝ)⁻¹,s)) ≤ L := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact a
    change C s + (m:ℝ) • D ∈ L at b
    change D + (m:ℝ)⁻¹ • C s ∈ L
    have z : (m:ℝ) ≠ 0 := by positivity
    simpa [smul_add,inv_smul_smul₀ z,add_comm] using L.smul_mem ((m:ℝ)⁻¹) b
  rw [show span _ = ⊤ from hm s hs] at le
  exact eq_top_iff.mpr le

end SwitchingUES.Supplement.LieTest
