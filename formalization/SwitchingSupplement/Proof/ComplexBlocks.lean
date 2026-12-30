module

public import SwitchingSupplement.Proof.Branches

/-! Quantification and effective access for indexed complex vectors. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


variable {X Y : Type} [Context X] [Context Y] {I : X → Type} [∀ x, Named (I x)]
  {r : Y → X} {v w : (x : X) → I x → ℂ}

def ZV (v : (x : X) → I x → ℂ) := AZ fun z : Sigma I => v z.1 z.2

theorem ZV.get (h : ZV v) (hr : Over r) {i : (y : Y) → I (r y)} (hi : M i) :
    AZ fun y => v (r y) (i y) := AZ.via h (hr.extend hi)

theorem ZV.use (h : ZV v) {i : ∀ x, I x} (hi : M i) :
    AZ fun x => v x (i x) := h.get Over.id hi

theorem ZV.via (h : ZV v) (hr : Over r) : ZV fun y => v (r y) := h.get (hr.comp base) index

theorem ZV.eq (h : ZV v) (g : ZV w) (l : Listed I) :
    Test fun x => v x = w x :=
  (l.every (p := fun x i => v x i = w x i) (AZ.eq h g)).congr fun _ => funext_iff.symm

theorem ZV.re (h : ZV v) : AV (fun x i => (v x i).re) := AZ.re h
theorem ZV.im (h : ZV v) : AV (fun x i => (v x i).im) := AZ.im h
theorem ZV.real {a : (x : X) → I x → ℝ} (h : AV a) :
    ZV (fun x i => (a x i : ℂ)) := AZ.real h

theorem ZV.option {f : (x : X) → Option (I x) → ℂ}
    (a : AZ (fun x => f x none)) (g : ZV (fun x i => f x (some i))) : ZV f :=
  ⟨AV.option (f := fun x i => (f x i).re) a.re g.re,AV.option (f := fun x i => (f x i).im) a.im g.im⟩

abbrev ComplexBlock (I : X → Type) := Block (fun x => I x × Bool)

def zval (z : ComplexBlock I) (i : I z.src) : ℂ := ⟨z.val (i,false),z.val (i,true)⟩

theorem ZV.read : ZV (zval (I := I)) :=
  ⟨slot base (index.tuple (M.const false)),slot base (index.tuple (M.const true))⟩

omit [Context X] [∀ x, Named (I x)] in
theorem surj (x : X) (a : I x → ℂ) :
    ∃ y, zval (I := I) ⟨x,y⟩ = a :=
  ⟨fun i => if i.2 then (a i.1).im else (a i.1).re,rfl⟩

theorem Listed.bindC (h : Listed I) {p : (x : X) → (I x → ℂ) → Prop}
    (hp : Test fun z : ComplexBlock I => p z.src (zval z)) :
    Test fun x => ∃ y : I x → ℂ, p x y := by
  refine ((h.prod (.fixed Bool)).bind
    (p := fun x y => p x (zval (I := I) ⟨x,y⟩)) hp).congr fun x => ?_
  constructor
  · exact fun ⟨q,hq⟩ => ⟨_,hq⟩
  rintro ⟨a,ha⟩
  obtain ⟨y,rfl⟩ := surj (I := I) x a
  exact ⟨_,ha⟩

theorem Listed.allC (h : Listed I) {p : (x : X) → (I x → ℂ) → Prop}
    (hp : Test fun z : ComplexBlock I => p z.src (zval z)) :
    Test fun x => ∀ y : I x → ℂ, p x y :=
  (h.bindC (p := fun x y => ¬ p x y) hp.not).not.congr fun _ => by simp

theorem allComplex {p : X → ℂ → Prop}
    (hp : Test fun z : ComplexBlock (fun _ : X => Unit) => p z.src (zval z ())) :
    Test fun x => ∀ y, p x y :=
  ((Listed.fixed Unit).allC (p := fun x y => p x (y ())) hp).congr fun _ =>
    ⟨fun h y => h (fun _ => y),fun h y => h (y ())⟩

theorem someComplex {p : X → ℂ → Prop}
    (hp : Test fun z : ComplexBlock (fun _ : X => Unit) => p z.src (zval z ())) :
    Test fun x => ∃ y, p x y :=
  (allComplex (p := fun x y => ¬ p x y) hp.not).not.congr fun _ => by simp

end SwitchingUES.Supplement.Uniform
