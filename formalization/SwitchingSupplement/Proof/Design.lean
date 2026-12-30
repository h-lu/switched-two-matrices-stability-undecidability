module

public import SwitchingSupplement.Proof.SenseCheck

/-! A single terminating search for the tensor degree, finite test rows and readouts in every positive parameter dimension. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

abbrev grade (m : ℕ) := m + 1 + 2

structure Design where
  G : Graph.Master
  D : Driver G
  m : ℕ → ℕ
  r : ℕ → ℕ
  W : ∀ d, TestRows (GridIx (D.n d)) (m d+1) (r d)
  R : ∀ d, BankRows d (D.n d) (grade (m d))
  proof : ∀ d, certified (D.B d) ((G.sys d).E 0) (W d)
  value : ∀ d, senses (D.B d) (G.sys d) (axis D d) (R d)
  cm : C m
  cr : C r
  cw : RowTable W
  ct : RowTable R

abbrev Draft := ℕ × ℕ × List ℚ × List ℚ

variable {G : Graph.Master} (D : Driver G)

def tests (d : ℕ) (t : Draft) : TestRows (GridIx (D.n d)) (t.1+1) t.2.1 :=
  Uniform.unpack _ _ t.2.2.1

def taps (d : ℕ) (t : Draft) : BankRows d (D.n d) (grade t.1) :=
  Uniform.unpack _ _ t.2.2.2

def adequate (d : ℕ) (t : Draft) :=
  certified (D.B d) ((G.sys d).E 0) (tests D d t) ∧
  senses (D.B d) (G.sys d) (axis D d) (taps D d t)

theorem exists_draft (d : ℕ) : ∃ t, adequate D d t := by
  obtain ⟨a,h⟩ := certify (D.B d) ((G.sys d).E 0)
  obtain ⟨b,g⟩ := sensors_exist (D.B d) (G.sys d) (axis D d)
  obtain ⟨r,W,hW⟩ := h (max a b) (le_max_left _ _)
  obtain ⟨R,hR⟩ := g (grade (max a b)) (by unfold grade; omega)
  obtain ⟨l,rfl⟩ := Uniform.pack W
  obtain ⟨u,rfl⟩ := Uniform.pack R
  exact ⟨(max a b,r,l,u),hW,hR⟩

theorem draft_test : Uniform.Semi fun z : Trial => adequate D z.1 (attempt Draft z) := by
  have t := C.attempt Draft
  exact (cert_test D (d := fun z : Trial => z.1) C.dim t.fst t.snd.fst (W := fun z => tests D z.1 (attempt Draft z))
    (.unpack t.snd.snd.fst)).and
    (sense_test D (d := fun z : Trial => z.1) C.dim (t.fst.natSucc.natAdd (C.const 2))
      (F := fun z => taps D z.1 (attempt Draft z)) (.unpack t.snd.snd.snd)).done.semi

theorem design : Nonempty Design := by
  obtain ⟨G⟩ := Graph.master
  obtain ⟨D⟩ := driver G
  obtain ⟨t,ht,e⟩ := Uniform.select (p := adequate D) (draft_test D) (exists_draft D)
  exact ⟨G,D,_,_,fun d => tests D d (t d),fun d => taps D d (t d),fun d => (e d).1,
    fun d => (e d).2,ht.fst,ht.snd.fst,.unpack ht.snd.snd.fst,.unpack ht.snd.snd.snd⟩

end SwitchingUES.Supplement.Lift
