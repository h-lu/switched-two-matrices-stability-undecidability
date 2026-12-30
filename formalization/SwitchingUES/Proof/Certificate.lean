module

public import SwitchingUES.Proof.TableGraph
public import SwitchingUES.Proof.Algebraic

/-! Choose one finite auxiliary cube for edges and place its entries at the destination. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


abbrev Port := Unit ⊕ Key ⊕ Key
abbrev Triplet := I × CodeVec × CodeVec

def ports (x : Triplet) : Port → ℝ := Sum.elim (fun _ => x.1.val)
  (Sum.elim (fun i => (x.2.1 i).val) (fun i => (x.2.2 i).val))

theorem port_gate (u : Prog) : Gate ports (fun x => links u x.1 x.2.1 x.2.2) :=
  links_gate u (Poly.var (V := ports) (.inl ()))
    (fun i => Poly.var (V := ports) (.inr (.inl i)))
    (fun i => Poly.var (V := ports) (.inr (.inr i)))

structure Certificate (u : Prog) (K : Type) where
  F : ((Port ⊕ K) → ℝ) → ℝ
  rat : Poly id F
  spec : ∀ s x y, links u s x y ↔
    ∃ w : K → I, F (Sum.elim (ports (s,x,y)) (fun i => (w i).val)) = 0

theorem certificate (u : Prog) :
    ∃ K : Type, Nonempty (Fintype K) ∧ Nonempty (Certificate u K) := by
  obtain ⟨A,C,f,hf,e⟩ := port_gate u
  obtain ⟨F,hF,lift⟩ := hf.lift
  refine ⟨C.idx,⟨C.fin⟩,⟨F,hF,fun s x y => ?_⟩⟩
  refine (e (s,x,y)).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨C.get a,(lift ((s,x,y),a)).trans ha⟩
  · rintro ⟨w,hw⟩
    obtain ⟨a,rfl⟩ := C.onto w
    exact ⟨a,(lift ((s,x,y),a)).symm.trans hw⟩

theorem coded_path (u : Prog) (s : I) :
    Endless (links u s) ↔ Endless (Edge digits (machine u s.val)) := by
  constructor
  · rintro ⟨f,hf⟩
    choose n m h hn hm using fun i => (links_iff _ _ _ _).mp (hf i)
    refine ⟨n,fun i => ?_⟩
    rw [← node_inj ((hm i).trans (hn (i+1)).symm)]
    exact h i
  · rintro ⟨f,hf⟩
    exact ⟨fun n => nodeCode (f n), fun n => (links_iff _ _ _ _).mpr ⟨_,_, hf n,rfl,rfl⟩⟩

end SwitchingUES.Registers
