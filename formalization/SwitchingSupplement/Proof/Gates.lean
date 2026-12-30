module

public import SwitchingSupplement.Proof.Recognition

/-! Polynomial implementation of the restart guard on a bounded cube, with one coordinate selected per edge. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers Turing PartrecToTM2

variable {X J : Type} {V : X → J → ℝ} {c s f g : X → I} {w z : X → Work}

def floorLane (a : I) : I :=
  ⟨11*a.val/16, by constructor <;> linarith [a.property.1,a.property.2]⟩
def ceilLane (a : I) : I :=
  ⟨15*a.val/16, by constructor <;> linarith [a.property.1,a.property.2]⟩
def scaled (a b : I) : I :=
  ⟨level a.val b.val, by
    unfold level; constructor <;>
      nlinarith [a.property.1,a.property.2,b.property.1,b.property.2]⟩

def selectGuard (a b : I) (k : Bool) (x : I) := Match k a.val b.val x.val

theorem selectW (hc : Wire V c) (hs : Wire V s) (hf : Wire V f) (k : Bool) :
    Gate V (fun x => selectGuard (c x) (s x) k (f x)) := by
  have lo : Wire V (fun x => floorLane (c x)) := by
    simpa [Wire,floorLane] using ((Poly.rat 11).mul hc).div 16
  have hi : Wire V (fun x => ceilLane (c x)) := by
    simpa [Wire,ceilLane] using ((Poly.rat 15).mul hc).div 16
  have md : Wire V (fun x => scaled (c x) (s x)) := by
    simpa [Wire,scaled,level] using
      (((Poly.rat 12).add ((Poly.rat 2).mul hs)).mul hc).div 16
  apply (lo.le hf).and
  apply (hf.le hi).and
  cases k
  · exact md.le hf
  · exact hf.le md

theorem upW (hf : Wire V f) (b : Bool) :
    Wire V (fun x => up b (f x)) := by
  cases b
  · simpa [Wire,up] using Poly.div hf 2
  simpa [Wire,up] using (Poly.one.add hf).div 2

theorem doW (hc : Wire V c) (hs : Wire V s) (hf : Wire V f) (hg : Wire V g)
    (b : Bool) (a : Cmd) :
    Gate V (fun x => Do (selectGuard (c x) (s x)) b (f x) (g x) a) := by
  rcases a with _|_|⟨_|_,k⟩
  · exact hg.eq (hf.stampW false)
  · exact hf.eq (hg.stampW true)
  · simp only [Do]
    apply Gate.bind Registers.single
    exact ((hf.fst _).eq (Wire.bound.stampW b)).and
      ((hg.fst _).eq ((upW Wire.bound k).stampW b))
  simp only [Do]
  apply Gate.bind Registers.single
  exact ((hf.fst _).eq (Wire.bound.stampW b)).and
    (((hg.fst _).eq (Wire.bound.stampW b)).or
      ((selectW (hc.fst _) (hs.fst _) Wire.bound k).and ((hg.fst _).eq (Wire.bound.stampW true))))

theorem writeW {t : X → Data} (ht : ArrayW V t) (a : Cmd) :
    ArrayW V (fun x => write a (t x)) :=
  ht.update K'.main ((((ht .main).stampW (some (symbol (opcode a).2.2))).stampW
    (some (symbol (opcode a).2.1))).stampW (some (symbol (opcode a).1)))

theorem restartW (u : Prog) (hc : Wire V c) (hs : Wire V s) (hw : WorkW V w) (hz : WorkW V z) :
    Gate V (fun x => Restart u (selectGuard (c x) (s x)) (w x) (z x)) := by
  unfold Restart
  apply Gate.finite
  intro a
  apply Gate.finite
  intro b
  apply Gate.bind Registers.single
  exact ((hw.tag.fst _).eq (Wire.bound.stampW (done u))).and
    (((hz.tag.fst _).eq (((Wire.bound.stampW (a,b)).stampW
      (none : Rule u)).stampW (ready u))).and
      (((hw.data.eq (writeW hz.data a)).fst _).and ((doW hc hs hw.reg hz.reg b a).fst _)))

variable {d : ℕ} {t : Point (d+1)}

def laneAt (i : ℕ) : I := ⟨width i,(width_pos i).le,width_le i⟩
def paramAt (h : t ∈ Supplement.cube (d+1)) (i : Fin (d+1)) : I := ⟨_,h.1 i,h.2 i⟩

theorem choices (h : t ∈ Supplement.cube (d+1)) (u : Prog) (q : ℝ) (x y : Work) :
    Step u q (Guard t) x y ↔ ∃ i : Fin (d+1), Step u q (selectGuard (laneAt i) (paramAt h i)) x y := by
  have act (f : Bool) (c : Cmd) :
      Do (Guard t) f x.x y.x c ↔ ∃ i : Fin (d+1), Do (selectGuard (laneAt i) (paramAt h i)) f x.x y.x c := by
    rcases c with _|_|⟨_|_,k⟩
    · exact ⟨fun a => ⟨0,a⟩,fun ⟨_,b⟩ => b⟩
    · exact ⟨fun a => ⟨0,a⟩,fun ⟨_,b⟩ => b⟩
    · exact ⟨fun a => ⟨0,a⟩,fun ⟨_,b⟩ => b⟩
    constructor
    · rintro ⟨z,hz,e|⟨⟨i,hi⟩,e⟩⟩
      · exact ⟨0,z,hz,.inl e⟩
      exact ⟨i,z,hz,.inr ⟨hi,e⟩⟩
    rintro ⟨i,z,hz,e|⟨hi,e⟩⟩
    · exact ⟨z,hz,.inl e⟩
    exact ⟨z,hz,.inr ⟨⟨i,hi⟩,e⟩⟩
  constructor
  · rintro (a|⟨b,k,z,hx,hy,e,r⟩)
    · exact ⟨0,.inl a⟩
    obtain ⟨i,g⟩ := (act k b).mp r
    exact ⟨i,.inr ⟨b,k,z,hx,hy,e,g⟩⟩
  rintro ⟨i,a|⟨b,k,z,hx,hy,e,r⟩⟩
  · exact .inl a
  exact .inr ⟨b,k,z,hx,hy,e,(act k b).mpr ⟨i,r⟩⟩

end SwitchingUES.Supplement.Scanner
