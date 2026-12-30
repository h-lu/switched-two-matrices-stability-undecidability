module

public import SwitchingSupplement.Proof.Array

/-! Represent complex polynomials in the real decision procedure by pairs of real polynomials. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open QE FeedbackProof FeedbackProof.Eff Computable

abbrev ZP := RP × RP

namespace ZP
def value (v : Env) (p : ZP) : ℂ := ⟨ev v p.1,ev v p.2⟩
def rat (q : ℚ) : ZP := (lit q,lit 0)

def add (p q : ZP) : ZP := (plus p.1 q.1,plus p.2 q.2)
def mul (p q : ZP) : ZP :=
  (minus (times p.1 q.1) (times p.2 q.2),plus (times p.1 q.2) (times p.2 q.1))

def total (l : List ZP) : ZP := l.foldr add (rat 0)
def prod (l : List ZP) : ZP := l.foldr mul (rat 1)

variable (v : Env) (p q : ZP)
@[simp] theorem value_rat (a : ℚ) : value v (rat a) = (a : ℂ) := by
  apply Complex.ext <;> simp [rat,value]

@[simp] theorem value_add : value v (add p q) = value v p + value v q := by
  apply Complex.ext <;> simp [add,value]

@[simp] theorem value_mul : value v (mul p q) = value v p * value v q := by
  apply Complex.ext <;> simp [mul,value]

@[simp] theorem value_total (l : List ZP) : value v (total l) = (l.map (value v)).sum := by
  unfold total; induction l <;> simp [*]

@[simp] theorem value_prod (l : List ZP) : value v (prod l) = (l.map (value v)).prod := by
  unfold prod; induction l <;> simp [*]

variable {X : Type} [Primcodable X] {a b : X → ZP} {l : X → List ZP}

@[fun_prop] theorem cRat {u : X → ℚ} (h : Computable u) :
    Computable fun x => rat (u x) := by unfold rat; fun_prop

@[fun_prop] theorem cAdd (ha : Computable a) (hb : Computable b) :
    Computable fun x => add (a x) (b x) := by unfold add; fun_prop

@[fun_prop] theorem cMul (ha : Computable a) (hb : Computable b) :
    Computable fun x => mul (a x) (b x) := by unfold mul; fun_prop

@[fun_prop] theorem cTotal (h : Computable l) : Computable fun x => total (l x) :=
  Eff.foldr h (const _) (g := fun _ => add) (cAdd (fst.comp snd) (snd.comp snd))

@[fun_prop] theorem cProd (h : Computable l) : Computable fun x => prod (l x) :=
  Eff.foldr h (const _) (g := fun _ => mul) (cMul (fst.comp snd) (snd.comp snd))

end ZP

variable {X Y : Type} [Context X] [Context Y] {I : X → Type} [∀ x, Named (I x)]
  {a b : X → ℂ} {r : Y → X} {p : X → Prop}

structure AZ (a : X → ℂ) : Prop where
  re : Al fun x => (a x).re
  im : Al fun x => (a x).im

attribute [fun_prop] AZ

theorem AZ.congr (h : AZ a) (e : ∀ x, a x = b x) : AZ b := funext e ▸ h

theorem AZ.via (h : AZ a) (hr : Over r) : AZ fun y => a (r y) :=
  ⟨h.re.via hr,h.im.via hr⟩

theorem AZ.code : AZ a ↔ ∃ f : X → ZP, C f ∧ ∀ x v, knows x v → ZP.value v (f x) = a x := by
  constructor
  · rintro ⟨⟨f,hf,ef⟩,g,hg,eg⟩
    exact ⟨_,hf.pair hg,fun x v h => Complex.ext (ef x v h) (eg x v h)⟩
  rintro ⟨f,c,e⟩
  exact ⟨⟨_,c.fst,fun x v h => congrArg Complex.re (e x v h)⟩,
    ⟨_,c.snd,fun x v h => congrArg Complex.im (e x v h)⟩⟩

@[fun_prop] theorem AZ.real {a : X → ℝ} (h : Al a) :
    AZ fun x => (a x : ℂ) := ⟨h,Al.zero⟩

@[fun_prop] theorem AZ.rat {u : X → ℚ} (h : C u) : AZ fun x => (u x : ℂ) :=
  AZ.code.mpr ⟨_,h.lift (ZP.cRat Computable.id),fun _ _ _ => ZP.value_rat _ _⟩

@[fun_prop] theorem AZ.one : AZ fun _ : X => 1 := ⟨Al.one,Al.zero⟩
@[fun_prop] theorem AZ.zero : AZ fun _ : X => 0 := ⟨Al.zero,Al.zero⟩
@[fun_prop] theorem AZ.imag : AZ fun _ : X => Complex.I := ⟨Al.zero,Al.one⟩

@[fun_prop] theorem AZ.add (h : AZ a) (g : AZ b) : AZ fun x => a x + b x :=
  ⟨h.re.add g.re,h.im.add g.im⟩

@[fun_prop] theorem AZ.mul (h : AZ a) (g : AZ b) : AZ fun x => a x * b x :=
  ⟨((h.re.mul g.re).sub (h.im.mul g.im)).congr fun _ => (Complex.mul_re ..).symm,
   ((h.re.mul g.im).add (h.im.mul g.re)).congr fun _ => (Complex.mul_im ..).symm⟩

@[fun_prop] theorem AZ.norm (h : AZ a) : Al fun x => Complex.normSq (a x) :=
  (h.re.mul h.re).add (h.im.mul h.im)

@[fun_prop] theorem AZ.eq (h : AZ a) (g : AZ b) : Test fun x => a x = b x :=
  ((h.re.eq g.re).and (h.im.eq g.im)).congr fun _ => Complex.ext_iff.symm

@[fun_prop] theorem AZ.ne (h : AZ a) (g : AZ b) : Test fun x => a x ≠ b x := (h.eq g).not

variable {v : (x : X) → I x → ℂ} [∀ x, Fintype (I x)]

theorem Listed.zadd (h : Listed I) (g : AZ fun z : Sigma I => v z.1 z.2) :
    AZ fun x => ∑ i, v x i :=
  ⟨(h.add (v := fun x i => (v x i).re) g.re).congr fun _ => by simp,
   (h.add (v := fun x i => (v x i).im) g.im).congr fun _ => by simp⟩

theorem Listed.zmul (h : Listed I) (g : AZ fun z : Sigma I => v z.1 z.2) :
    AZ fun x => ∏ i, v x i := by
  obtain ⟨l,c,e⟩ := h.unique
  obtain ⟨p,hp,b⟩ := AZ.code.mp g
  let f (x : X) (i : I x) := p ⟨x,i⟩
  refine AZ.code.mpr ⟨fun x => ZP.prod ((l x).map (f x)),
    (c.collect (f := f) hp).lift (ZP.cProd Computable.id),fun x a ha => ?_⟩
  rw [ZP.value_prod,List.map_map,prod_map e]
  exact Finset.prod_congr rfl fun i _ => b ⟨x,i⟩ a ha

@[fun_prop] theorem AZ.pow {n : X → ℕ} (h : AZ a) (c : C n) : AZ fun x => (a x)^(n x) :=
  ((Listed.fin c).zmul (v := fun x _ => a x) (h.via base)).congr fun _ => by simp

end SwitchingUES.Supplement.Uniform
