module

public import SwitchingSupplement.Proof.AngularCode

/-! Evaluate rational polynomials of the two clock coordinates symbolically, including in varying dimensions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Waves QE FeedbackProof FeedbackProof.Eff Computable
open SwitchingUES.Supplement.Uniform

def chooseBit (a b : ZP) (i : ℕ) := if i = 0 then a else b

def compile (a b : ZP) (p : RP) :=
  ZP.total (p.map fun w => ZP.mul (ZP.rat w.1) (ZP.prod (w.2.map (chooseBit a b))))

theorem cCompile : Computable fun z : ZP × ZP × RP => compile z.1 z.2.1 z.2.2 := by
  apply ZP.cTotal
  apply Eff.map (snd.comp snd) (g := fun (z : ZP × ZP × RP) (w : ℚ × List ℕ) =>
    ZP.mul (ZP.rat w.1) (ZP.prod (w.2.map (chooseBit z.1 z.2.1))))
  refine ZP.cMul (ZP.cRat (fst.comp snd)) (ZP.cProd ?_)
  apply Eff.map (snd.comp snd) (g := fun (z : (ZP × ZP × RP) × ℚ × List ℕ) => chooseBit z.1.1 z.1.2.1)
  exact Eff.choose (Eff.eq snd (const 0)) (fst.comp (fst.comp fst)) (fst.comp (snd.comp (fst.comp fst)))

theorem compile_spec {p : Phase} {a b : ZP} {v : Env} (ha : ZP.value v a = p false)
    (hb : ZP.value v b = p true) (F : RP) :
    ZP.value v (compile a b F) = MvPolynomial.aeval p (decode F) := by
  have h : ZP.value v ∘ chooseBit a b = fun i => p (bit i) := by
    funext i; by_cases e : i = 0 <;> simp [chooseBit,e,ha,hb,bit]
  rw [compile,ZP.value_total,List.map_map]
  simp only [decode,interp,map_list_sum,List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply,ZP.value_mul,ZP.value_rat,ZP.value_prod,
    List.map_map,h,map_mul,MvPolynomial.aeval_C,map_list_prod]
  simp [Function.comp_def]

variable {X : Type} [Context X] {p : X → Phase} {a b : X → Ang}

def Clock (a : X → Ang) := ∃ f : X → RP, Uniform.C f ∧ ∀ x, decode (f x) = a x

theorem Clock.congr (h : Clock a) (e : ∀ x, a x = b x) : Clock b := funext e ▸ h

theorem Clock.eval (h : Clock a) (g : ZV p) : AZ fun x => MvPolynomial.aeval (p x) (a x) := by
  obtain ⟨f,c,e⟩ := h
  obtain ⟨u,cu,eu⟩ := AZ.code.mp (g.use (M.const false))
  obtain ⟨v,cv,ev⟩ := AZ.code.mp (g.use (M.const true))
  refine AZ.code.mpr ⟨_,(cu.pair (cv.pair c)).lift cCompile,fun x w hw => ?_⟩
  rw [← e]; exact compile_spec (p := p x) (eu x w hw) (ev x w hw) (f x)

theorem Clock.rat {q : X → ℚ} (h : Uniform.C q) : Clock fun x => MvPolynomial.C (q x) :=
  ⟨_,h.lift (cLit Computable.id),fun _ => literal _⟩

theorem Clock.var (i : Bool) : Clock fun _ : X => MvPolynomial.X i :=
  ⟨_,Uniform.C.const (vr i.toNat),fun _ => by cases i <;> exact variable_ _⟩

theorem Clock.one : Clock fun _ : X => 1 := by simpa using Clock.rat (X := X) (Uniform.C.const (1:ℚ))

theorem Clock.neg (h : Clock a) : Clock fun x => -a x := by
  obtain ⟨f,c,e⟩ := h
  exact ⟨_,c.lift (cOpp Computable.id),fun x => by simp [e]⟩

theorem Clock.add (h : Clock a) (g : Clock b) : Clock fun x => a x + b x := by
  obtain ⟨f,c,e⟩ := h
  obtain ⟨k,d,l⟩ := g
  exact ⟨_,c.lift₂ d (cPlus fst snd),fun x => by simp [e,l]⟩

theorem Clock.mul (h : Clock a) (g : Clock b) : Clock fun x => a x * b x := by
  obtain ⟨f,c,e⟩ := h
  obtain ⟨k,d,l⟩ := g
  exact ⟨_,c.lift₂ d (cTimes fst snd),fun x => by simp [e,l]⟩

theorem Clock.pow {n : X → ℕ} (h : Clock a) (g : Uniform.C n) :
    Clock fun x => a x ^ n x := by
  obtain ⟨f,c,e⟩ := h
  exact ⟨_,c.lift₂ g (cPower fst snd),fun x => by simp [e]⟩

theorem Clock.choose {q : X → Prop} [DecidablePred q] (c : Checks q)
    (h : Clock a) (g : Clock b) : Clock fun x => if q x then a x else b x := by
  obtain ⟨f,d,e⟩ := h
  obtain ⟨k,r,l⟩ := g
  exact ⟨_,c.choose d r,fun x => by dsimp only; split <;> simp [e,l]⟩

theorem Clock.option {I : X → Type} [∀ x, Named (I x)] {v : (x : X) → I x → Ang}
    {m : (x : X) → Option (I x)} (h : M m) (e : Clock a)
    (g : Clock fun z : Sigma I => v z.1 z.2) : Clock fun x => (m x).elim (a x) (v x) := by
  obtain ⟨f,d,u⟩ := e
  obtain ⟨k,r,l⟩ := g
  refine ⟨_,Uniform.C.option h d (f := fun x i => k ⟨x,i⟩) r,fun x => ?_⟩
  dsimp only
  cases m x with
  | none => exact u x
  | some i => exact l ⟨x,i⟩

end SwitchingUES.Supplement.Harmonic
