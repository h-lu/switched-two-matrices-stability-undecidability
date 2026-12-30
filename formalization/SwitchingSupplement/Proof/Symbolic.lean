module

public import SwitchingSupplement.Proof.Numbering

/-! Uniform polynomial expressions and tests, with real variables universally interpreted in all compatible environments. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable QE

variable {X Y : Type} [Context X] [Context Y] {s : X → Y} {a b c : X → ℝ}
  {p q : X → Prop} {I : X → Type} [∀ x, Named (I x)]

def Al (a : X → ℝ) :=
  ∃ F : X → RP, C F ∧ ∀ x v, knows x v → ev v (F x) = a x

def Test (p : X → Prop) :=
  ∃ F : X → Formula, C F ∧ ∀ x v, knows x v → (Truth v (F x) ↔ p x)

attribute [fun_prop] Al Test

theorem Al.congr (h : Al a) (e : ∀ x, a x = b x) : Al b := funext e ▸ h

theorem Test.congr (h : Test p) (e : ∀ x, p x ↔ q x) : Test q :=
  (funext fun x => propext (e x) : p = q) ▸ h

theorem Al.via {a : Y → ℝ} (h : Al a) (e : Over s) : Al fun x => a (s x) := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨_,hf.restrict e,fun x v hv => h _ _ (e.keep _ _ hv)⟩

theorem Test.close (h : Test p) (e : ∀ x : X, knows x 0) : Checks p := by
  obtain ⟨F,⟨f,hf,b⟩,t⟩ := h
  exact ⟨_,ground_test hf,fun x => by rw [b]; exact t _ _ (e _)⟩

theorem Checks.test (h : Checks p) : Test p := by
  classical
  exact ⟨_,h.choose (C.const yes) (C.const no),fun x _ _ => by by_cases b : p x <;> simp [b]⟩

@[fun_prop] theorem Al.rat {u : X → ℚ} (h : C u) : Al fun x => (u x:ℝ) := by
  exact ⟨_,h.lift (cLit Computable.id),fun _ _ _ => ev_lit _ _⟩

theorem Al.rational (u : ℚ) : Al (fun _ : X => (u:ℝ)) := Al.rat (C.const u)

@[fun_prop] theorem Al.zero : Al (fun _ : X => 0) := by simpa using (Al.rational (X := X) 0)
@[fun_prop] theorem Al.one : Al (fun _ : X => 1) := by simpa using (Al.rational (X := X) 1)

@[fun_prop] theorem Al.nat {n : X → ℕ} (h : C n) : Al fun x => (n x:ℝ) := by
  simpa using Al.rat h.qNat

@[fun_prop] theorem Al.ofNat (n : ℕ) [n.AtLeastTwo] : Al (fun _ : X => ofNat(n)) := by
  exact (Al.nat (X := X) (C.const n)).congr fun _ => by norm_cast

@[fun_prop] theorem Al.neg (h : Al a) : Al (fun x => -a x) := by
  obtain ⟨f,hf,u⟩ := h
  exact ⟨_,hf.lift (cOpp Computable.id),fun x v hv => by rw [ev_opp,id_eq,u _ _ hv]⟩

@[fun_prop] theorem Al.add (h : Al a) (k : Al b) : Al (fun x => a x + b x) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,w⟩ := k
  exact ⟨_,hf.lift₂ hg (cPlus fst snd),fun x v hv => by rw [ev_plus,u _ _ hv,w _ _ hv]⟩

@[fun_prop] theorem Al.sub (h : Al a) (k : Al b) : Al (fun x => a x - b x) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg _ _).symm

@[fun_prop] theorem Al.mul (h : Al a) (k : Al b) : Al (fun x => a x * b x) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,w⟩ := k
  exact ⟨_,hf.lift₂ hg (cTimes fst snd),fun x v hv => by rw [ev_times,u _ _ hv,w _ _ hv]⟩

@[fun_prop] theorem Al.pow {n : X → ℕ} (h : Al a) (k : C n) : Al (fun x => a x ^ n x) := by
  obtain ⟨f,hf,u⟩ := h
  exact ⟨_,hf.lift₂ k (cPower fst snd),fun x v hv => by rw [ev_power,u _ _ hv]⟩

@[fun_prop] theorem Al.divQ {u : X → ℚ} (h : Al a) (k : C u) :
    Al (fun x => a x / (u x:ℝ)) := by simpa [div_eq_mul_inv] using h.mul (Al.rat k.qInv)

@[fun_prop] theorem Al.choose [DecidablePred p] (h : Checks p) (u : Al a) (w : Al b) :
    Al (fun x => if p x then a x else b x) := by
  obtain ⟨f,hf,j⟩ := u
  obtain ⟨g,hg,k⟩ := w
  exact ⟨_,h.choose hf hg,fun x v hv => by dsimp only; split <;> [exact j _ _ hv;exact k _ _ hv]⟩

@[fun_prop] theorem Al.eq (h : Al a) (k : Al b) : Test (fun x => a x = b x) := by
  obtain ⟨f,hf,e⟩ := h.sub k
  exact ⟨_,hf.lift (cAtom (const true) Computable.id),fun x v hv => by
    rw [true_eq,id_eq,e _ _ hv,sub_eq_zero]⟩

@[fun_prop] theorem Al.lt (h : Al a) (k : Al b) : Test (fun x => a x < b x) := by
  obtain ⟨f,hf,e⟩ := k.sub h
  exact ⟨_,hf.lift (cAtom (const false) Computable.id),fun x v hv => by
    rw [true_pos,id_eq,e _ _ hv,sub_pos]⟩

@[fun_prop] theorem Test.not (h : Test p) : Test (fun x => ¬p x) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,hf.lift (cNegate Computable.id),fun _ _ hv => true_negate.trans (e _ _ hv).not⟩

@[fun_prop] theorem Al.le (h : Al a) (k : Al b) : Test (fun x => a x ≤ b x) :=
  (k.lt h).not.congr fun _ => not_lt

@[fun_prop] theorem Test.and (h : Test p) (k : Test q) : Test (fun x => p x ∧ q x) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,w⟩ := k
  exact ⟨_,hf.lift₂ hg (cBoth fst snd),fun x v hv => by rw [true_both,u _ _ hv,w _ _ hv]⟩

@[fun_prop] theorem Test.or (h : Test p) (k : Test q) : Test (fun x => p x ∨ q x) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨g,hg,w⟩ := k
  exact ⟨_,hf.lift₂ hg (cEither fst snd),fun x v hv => by rw [true_either,u _ _ hv,w _ _ hv]⟩

@[fun_prop] theorem Test.imp (h : Test p) (k : Test q) : Test (fun x => p x → q x) :=
  (h.not.or k).congr fun _ => by tauto

end SwitchingUES.Supplement.Uniform
