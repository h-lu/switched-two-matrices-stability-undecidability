module

public import SwitchingSupplement.Proof.PanelCheck
public import SwitchingSupplement.Proof.Sensors

/-! First-order tests for all readout rows, in the same finite dimensions as the tensor tests. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves Harmonic FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {G : Graph.Master} (D : Driver G) {p : ℕ}

def axis (d : ℕ) (i : Fin (d+1)) := Fin.castLE (D.width d) i

theorem inj_axis (d : ℕ) : Function.Injective (axis D d) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val (n := D.n d)) h)

variable {X : Type} [Context X] {d m n : X → ℕ}
  {u : (x : X) → Vec (GridIx (n x))} {R : (x : X) → BankRows (d x) (n x) (m x)}

theorem tapAxis {i : (x : X) → Fin (d x+1)} (h : M i) :
    M fun x => axis D (d x) (i x) := M.fin h.val

theorem wave_check {w : X → ℕ} {b : X → Bool} (hu : AV u) (hw : C w) (hb : M b) :
    Al fun x => waveValue (u x) (w x) (b x) := by
  have a := AZ.real (hu.use (M.none.tuple (M.const (some false))))
  have c := AZ.real (hu.use (M.none.tuple (M.const (some true))))
  have t := (a.add (c.mul AZ.imag)).pow hw
  exact Al.choose hb.bool t.im t.re

theorem tap_read (hn : C n) (hm : C m) (hr : RowTable R) (hu : AV u)
    {i : (x : X) → Tap (d x)} (hi : M i) :
    Al fun x => Lift.read (R x) (u x) (i x) :=
  (hr.row hi).act ((Harmonic.grid hn).power hm) (Harmonic.cPower hm hu)

variable {F : (x : X) → BankRows (d x) (D.n (d x)) (m x)}

theorem waves_test (hd : C d) (hm : C m) (hr : RowTable F)
    {v : (x : X) → Vec (GridIx (D.n (d x)))} (hv : AV v)
    {i : (x : X) → Fin (d x+1)} (hi : M i) {b : X → Bool} (hb : M b) :
    Test fun x => Lift.read (F x) (v x) (spoke (i x) (b x)) =
      waveValue (v x) ((D.B (d x)).U.w (axis D (d x) (i x))) (b x) := by
  have h := D.tuned.via hd.over
  exact (tap_read h.count hm hr hv (hi.tuple hb).inr).eq
    (wave_check hv (h.freq.get (tapAxis D hi)) hb)

theorem ratio_test (hd : C d) (hm : C m) (hr : RowTable F)
    {v : (x : X) → Vec (GridIx (D.n (d x)))} (hv : AV v)
    {p : X → Phase} {a : (x : X) → Waves.Data (G.k (d x))} {z : X → ℂ}
    (hp : ZV p) (ha : AV a) (hz : AZ z) : Test fun x =>
    (p x).circle → cx (v x) = showAt ((D.B (d x)).position (p x) (cx (a x))) (z x) (p x) →
    0 ≤ Lift.read (F x) (v x) root ∧ (p x true ≠ 0 → 0 < Lift.read (F x) (v x) root) ∧
      ∀ i, Lift.read (F x) (v x) (port i) =
        group (a x) false ((G.sys (d x)).E i).rho * Lift.read (F x) (v x) root := by
  have b := D.tuned.via hd.over
  have q := b.position hp (.real ha)
  have y := tap_read b.count hm hr hv (i := fun _ => root) M.none.inl
  apply (Harmonic.circle hp).imp
  apply ((ZV.real hv).eq (cShow q hz hp) (Harmonic.grid b.count)).imp
  apply (Al.zero.le y).and
  apply (((hp.use (M.const true)).ne AZ.zero).imp (Al.zero.lt y)).and
  apply (Uniform.Listed.fin hd.natSucc).every
  have r := Uniform.base (I := fun x => Fin (d x+1))
  exact (tap_read (b.count.restrict r) (hm.restrict r) (hr.via r) (hv.via r)
    Uniform.index.some.inl).eq
    (((cGroup ha false).get r (G.port (hd.restrict r) Uniform.index)).mul (y.via r))

theorem sense_test (hd : C d) (hm : C m) (hr : RowTable F) :
    Test fun x => senses (D.B (d x)) (G.sys (d x)) (axis D (d x)) (F x) := by
  have l := Harmonic.grid (D.tuned.count.restrict hd.over)
  apply Test.and
  · apply l.allReal
    apply (Al.eq (AV.read.use cBase) Al.one).imp
    apply (Uniform.Listed.fin (hd.natSucc.restrict src)).every
    apply (Uniform.Listed.fixed Bool).every
    exact waves_test D (hd.restrict ((src.comp Uniform.base).comp Uniform.base))
      (hm.restrict ((src.comp Uniform.base).comp Uniform.base))
      (hr.via ((src.comp Uniform.base).comp Uniform.base))
      (AV.read.via (Uniform.base.comp Uniform.base)) (Uniform.index.restrict Uniform.base) Uniform.index
  apply (Uniform.Listed.fixed Bool).allC
  have a := src (I := fun _ : X => Bool × Bool)
  apply (slots ((G.count hd).restrict a)).allReal
  have b := src (I := fun z : ComplexBlock (fun _ : X => Bool) => Slot (G.k (d z.src)))
  apply allComplex
  have c := src (I := fun _ : Block (fun z : ComplexBlock (fun _ : X => Bool) =>
    Slot (G.k (d z.src))) => Unit × Bool)
  have w := (a.comp b).comp c
  apply (l.via w).allReal
  exact ratio_test D (hd.restrict (w.comp src)) (hm.restrict (w.comp src)) (hr.via (w.comp src))
    AV.read (ZV.read.via ((b.comp c).comp src)) (AV.read.via (c.comp src))
    (ZV.read.get src (M.const ()))

end SwitchingUES.Supplement.Lift
