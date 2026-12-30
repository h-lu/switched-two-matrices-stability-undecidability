module

public import SwitchingSupplement.Proof.Simulate
public import SwitchingSupplement.Proof.Horizon

/-! A decidable prefix test for the single fixed line, with the same program and parameter at every horizon. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Nat.Partrec (Code)
open Pencils Waves FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {X : Type} [Context X] {N : X → ℕ} (G : Graph.Master) {q : X → ℚ}

theorem edge_test (hq : C q)
    {a : ∀ x, Table (G.k 0) (N x)} (ha : AV a)
    {l : ∀ x, Fin (N x+1)} (hl : M l) :
    Test fun x => ((G.sys 0).E 0).F (fun i => a x ((l x).castSucc,i))
      (fun i => a x ((l x).succ,i)) = 0 ∧
      ∀ j, a x ((l x).castSucc,((G.sys 0).E j).rho) = Slabs.single (q x) j := by
  have f : M (fun x => (l x).castSucc) := M.fin hl.val
  have g : M (fun x => (l x).succ) := M.fin hl.val.natSucc
  apply Test.and
  · apply G.edge (C.const 0)
    · exact ha.get base ((f.restrict base).tuple index)
    exact ha.get base ((g.restrict base).tuple index)
  apply (Uniform.Listed.fin (C.const 1)).every
  exact (ha.get base ((f.restrict base).tuple (G.port (C.const 0) index))).eq
    ((Al.rat hq).via base)

theorem test_prefix (hn : C N) (hq : C q) :
    Test fun x => Prefix (G.sys 0) (Slabs.single (q x)) (N x) := by
  apply ((Uniform.Listed.fin hn.natSucc.natSucc).prod (.fin (C.const (G.k 0)))).bind
  apply (Uniform.Listed.fin (hn.natSucc.restrict src)).every
  exact edge_test G (hq.restrict (src.comp base)) (AV.read.via base) index

def admits (z : Code × ℕ) :=
  Prefix (G.sys 0) (Slabs.single (Cutoff.center z.1)) z.2

theorem re_admits : REPred (admits G) := by
  have h := C.main.lift (Programs.cRead (X := Code × ℕ))
  obtain ⟨P,r,e⟩ := (test_prefix G h.snd (h.fst.lift Cutoff.cCenter)).done.semi
  exact (re_pull r (Primrec.encode.to_comp)).of_eq fun z => by
    simpa [admits,show input (Encodable.encode z) = Encodable.encode z from rfl] using e (Encodable.encode z)

theorem yes_admits (c : Code) (hc : ¬ (c.eval 0).Dom) (n : ℕ) : admits G (c,n) :=
  has_prefix ((Slabs.reduction (c,0)).mpr hc) _ _

theorem horizon {L : Line} (H : Design) (h : LineOfA L)
    (sound : ∀ (c : Code) (n : ℕ) v, Control v → ∀ y,
      (H.detector 0).Track v y (Slabs.single (Cutoff.center c)) (Icc (0:ℝ) (n:ℝ)) →
      Cutoff.Arc L (Cutoff.center c) n) :
    NoUpperBound L (horizons L) := by
  refine Cutoff.noHorizon h _ (re_admits H.G) (yes_admits H.G) ?_
  intro c n hc
  obtain ⟨v,hv,y,hy⟩ := H.follows hc
  exact sound c n v hv y hy

end SwitchingUES.Supplement.Lift
