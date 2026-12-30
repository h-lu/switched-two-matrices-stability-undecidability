module

public import SwitchingSupplement.Proof.ProbeRows

/-! Quantifier elimination for admissible samples and restoration of normalized complex points. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {X : Type} [Context X] {n k d : X → ℕ}

theorem cEnergy {x : (z : X) → Ax (n z) → ℂ} {z : X → ℂ}
    (hn : C n) (hx : ZV x) (hz : AZ z) : AZ fun y => energy (x y) (z y) :=
  ((ax hn).zadd (v := fun y i => x y i * x y i) (AZ.mul hx hx)).add (hz.mul hz)

theorem cShow {x : (z : X) → Ax (n z) → ℂ} {z : X → ℂ} {p : X → Phase}
    (hx : ZV x) (hz : AZ z) (hp : ZV p) : ZV fun y => showAt (x y) (z y) (p y) := by
  have a : ZV fun y => lhs 1 (x y) (z y) := ZV.option AZ.one (ZV.option hz hx)
  have b : ZV fun y => rhs 1 (p y) := ZV.option AZ.one hp
  exact (a.get Uniform.base Uniform.index.left).mul (b.get Uniform.base Uniform.index.right)

theorem cGroup {a : (z : X) → Waves.Data (k z)} (ha : AV a) (b : Bool) :
    AV fun z => group (a z) b :=
  ha.get Uniform.base ((M.const b).tuple Uniform.index).some

variable {G : Graph.Master} (D : Driver G) {u : (z : X) → Panel (D.n (d z))}
  {a : (z : X) → Waves.Data (G.k (d z))}

theorem cValid (hd : C d) (ha : AV a) : Test fun z => Valid ((G.sys (d z)).E 0) (a z) :=
  (((ha.use M.none).eq Al.one).and (G.edge hd (cGroup ha false) (cGroup ha true))).or
    (((ha.use M.none).eq Al.one.neg).and (G.edge hd (cGroup ha true) (cGroup ha false)))

theorem cSample_aux {z : X → ℂ} {b : (x : X) → Vec (GridIx (D.n (d x)))} {p : X → Phase}
    (hd : C d) (hb : AV b) (hp : ZV p) (ha : AV a) (hz : AZ z) : Test fun x =>
    (p x).circle ∧ Valid ((G.sys (d x)).E 0) (a x) ∧
    energy ((D.B (d x)).position (p x) (cx (a x))) (z x) = 1 ∧
    cx (b x) = showAt ((D.B (d x)).position (p x) (cx (a x))) (z x) (p x) := by
  have r := D.tuned.via hd.over
  have q := r.position hp (.real ha)
  exact (Harmonic.circle hp).and ((cValid hd ha).and (((cEnergy r.count q hz).eq AZ.one).and
    ((ZV.real hb).eq (cShow q hz hp) (Harmonic.grid r.count))))

theorem cSample {b : (x : X) → Vec (GridIx (D.n (d x)))} (hd : C d) (hb : AV b) :
    Test fun x => sample (D.B (d x)) ((G.sys (d x)).E 0) (b x) := by
  apply (Uniform.Listed.fixed Bool).bindC
  have s := src (I := fun _ : X => Bool × Bool)
  apply (slots ((G.count hd).restrict s)).bind
  have r := src (I := fun z : ComplexBlock (fun _ : X => Bool) => Slot (G.k (d z.src)))
  apply someComplex
  exact cSample_aux D (hd.restrict ((s.comp r).comp src)) (hb.via ((s.comp r).comp src))
    (ZV.read.via (r.comp src)) (AV.read.via src) (ZV.read.use (M.const ()))

theorem cReconstruct {p : X → Phase} {x : (z : X) → Ax (D.n (d z)) → ℂ}
    (hd : C d) (hp : ZV p) (hx : ZV x) :
    Test fun z => ∃ c, x z = (D.B (d z)).position (p z) c ∧
      ∀ a, c = cx a → Valid ((G.sys (d z)).E 0) a := by
  have k := slots (G.count hd)
  apply k.bindC
  have r := src (I := fun z => Slot (G.k (d z)) × Bool)
  have b := D.tuned.via (hd.over.comp r)
  apply ((hx.via r).eq (b.position (hp.via r) ZV.read) (ax b.count)).and
  apply (k.via r).allReal
  exact ((ZV.read.via src).eq (ZV.real AV.read) (k.via (r.comp src))).imp
    (cValid (hd.restrict (r.comp src)) AV.read)

theorem cRestore (hd : C d) (hu : ZV u) :
    Test fun x => restored (D.B (d x)) ((G.sys (d x)).E 0) (u x) := by
  have hn := D.tuned.count.restrict hd.over
  have h : ZV (fun z => px (u z)) :=
    hu.get Uniform.base (Uniform.index.some.some.tuple M.none)
  have g : AZ (fun z => pz (u z)) := hu.use (M.none.some.tuple M.none)
  have j : ZV (fun z => ph (u z)) := hu.get Uniform.base (M.none.tuple Uniform.index.some)
  exact (hu.eq (cShow h g j) (Harmonic.grid hn)).and
    (((cEnergy hn h g).eq AZ.one).and ((Harmonic.circle j).and
      (((j.use (M.const true)).ne AZ.zero).imp (cReconstruct D hd j h))))


variable {m r : X → ℕ}
  {W : (x : X) → TestRows (GridIx (D.n (d x))) (m x) (r x)}

theorem pass_test (hd : C d) (hm : C m) (hr : C r) (hw : RowTable W) :
    Test fun x => passes (D.B (d x)) ((G.sys (d x)).E 0) (W x) := by
  have k := Harmonic.grid (D.tuned.count.restrict hd.over)
  have l := k.power hm
  apply Test.and
  · apply k.allReal
    exact (cSample D (hd.restrict src) AV.read).imp ((hw.via src).zeroes
      (l.via src) (hr.restrict src) (Harmonic.cPower (hm.restrict src) AV.read))
  apply k.allC
  exact ((ZV.read.use cBase).eq AZ.one).imp
    (((hw.via src).zeroC (l.via src) (hr.restrict src) (cPure (hm.restrict src) ZV.read)).imp
      (cRestore D (hd.restrict src) ZV.read))

theorem cert_test [Ground X] {W : (x : X) → TestRows (GridIx (D.n (d x))) (m x+1) (r x)}
    (hd : C d) (hm : C m) (hr : C r) (hw : RowTable W) :
    Uniform.Semi fun x => certified (D.B (d x)) ((G.sys (d x)).E 0) (W x) :=
  (pass_test D hd hm.natSucc hr hw).done.semi.and (separations
    (D.tuned.count.restrict hd.over) hm hr (D.tuned.freq.via hd.over) hw)

end SwitchingUES.Supplement.Lift
