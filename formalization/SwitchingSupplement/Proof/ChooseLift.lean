module

public import SwitchingSupplement.Proof.QuotientCode

/-! Uniform enumeration of rational quotient data. Every finite witness has a code, and the exact conditions on a trial are decidable. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open SwitchingUES.Supplement.Uniform FeedbackProof FeedbackProof.Eff

abbrev Plan := ℚ × ℕ × List ℚ × List ℚ × List ℚ

def width (b : Plan) := b.2.1 + 1
def P (n : ℕ) (b : Plan) : Rect n (width b) ℚ :=
  Matrix.of fun i j => lookup b.2.2.1 (i,j)
def R (n : ℕ) (b : Plan) : Rect (width b) n ℚ :=
  Matrix.of fun i j => lookup b.2.2.2.1 (i,j)
def Q (b : Plan) (m : Fin 2) : Mat (width b) ℚ :=
  Matrix.of fun i j => lookup b.2.2.2.2 (m,i,j)

variable {X : Type} [Context X] {b : X → Plan} {n : X → ℕ}

theorem data (n : X → ℕ) (g : C b) :
    DataCode (fun x => P (n x) (b x)) (fun x => R (n x) (b x)) (fun x => Q (b x)) := by
  refine ⟨g.snd.fst.natSucc,?_,?_,?_⟩
  · exact Al.rat ((g.snd.snd.fst.restrict base).lookup index)
  · exact Al.rat ((g.snd.snd.snd.fst.restrict base).lookup index)
  intro Y _ r j h e
  exact Al.rat ((g.snd.snd.snd.snd.restrict (h.comp base)).lookup ((e.restrict base).tuple index))

variable {m p : ℕ} {k : Fin m} {H : ℚ → Point p → Family 2 m}

def passes (k : Fin m) (H : ℚ → Point p → Family 2 m) (b : Plan) :=
  Suitable k H b.1 (P m b) (R m b) (Q b)

theorem codes {l : ℕ} (a : 0 < l) {V : Rect m l ℚ} {W : Rect l m ℚ}
    {B : Fin 2 → Mat l ℚ} {ξ : ℚ} (u : Suitable k H ξ V W B) :
    ∃ b, passes k H b := by
  cases l with
  | zero => exact (Nat.lt_irrefl _ a).elim
  | succ l =>
    obtain ⟨v,hv⟩ := Uniform.store (K := Fin m × Fin (l+1)) (fun z => V z.1 z.2)
    obtain ⟨w,hw⟩ := Uniform.store (K := Fin (l+1) × Fin m) (fun z => W z.1 z.2)
    obtain ⟨b,hb⟩ := Uniform.store (K := Fin 2 × Fin (l+1) × Fin (l+1)) (fun z => B z.1 z.2.1 z.2.2)
    let y : Plan := (ξ,l,v,w,b)
    have e : P m y = V := Matrix.ext fun i j => congrFun hv (i,j)
    have f : R m y = W := Matrix.ext fun i j => congrFun hw (i,j)
    have g : Q y = B := funext fun z => Matrix.ext fun i j => congrFun hb (z,i,j)
    exact ⟨y,by rw [passes,e,f,g]; exact u⟩

theorem tested [Ground X] {p : X → ℕ} {k : ∀ x, Fin (n x)}
    {H : ∀ x, ℚ → Point (p x) → Family 2 (n x)} (g : C b)
    (h : FamilyCode n (fun x => H x (b x).1)) (hp : C p) (u : M k) :
    Checks fun x => passes (k x) (H x) (b x) :=
  cSuitable g.fst h hp u (data n g)

end SwitchingUES.Supplement.Positive
