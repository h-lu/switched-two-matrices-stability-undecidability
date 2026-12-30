module

public import SwitchingSupplement.Proof.Choice

/-! Real expressions without free variables evaluate to computable rationals. Serialize matrix lists in the exact input encoding. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable

class Ground (X : Type) [Context X] : Prop where
  satisfied : ∀ x : X, knows x 0

instance : Ground ℕ := ⟨fun _ => trivial⟩
instance {X : Type} [Context X] [Ground X] {I : X → Type} [∀ x, Named (I x)] :
    Ground (Sigma I) := ⟨fun z => Ground.satisfied z.1⟩

variable {X : Type} [Context X] {I : X → Type} [∀ x, Named (I x)]

theorem Test.done [Ground X] {P : X → Prop} (h : Test P) : Checks P :=
  h.close Ground.satisfied

theorem Al.extract [Ground X] {f : X → ℝ} (h : Al f) :
    ∃ u : X → ℚ, C u ∧ ∀ x, (u x:ℝ) = f x := by
  obtain ⟨q,hq,e⟩ := h
  exact ⟨_,hq.lift (QE.cGround Computable.id),
    fun x => (QE.ev_zero _).symm.trans (e x _ (Ground.satisfied _))⟩

theorem Al.down [Ground X] {a : X → ℚ} (h : Al (fun x => (a x:ℝ))) : C a := by
  obtain ⟨u,c,e⟩ := h.extract
  exact c.congr fun x => Rat.cast_injective (e x)

theorem semi_stable {a : X → Input} (h : C fun x => (a x).bits) :
    Semi fun x => UES (a x).real := by
  have neg : REPred fun b => inputGrowth (decodeInput b) < 0 := by
    simpa using full_re (effective_growth.2.atQ Computable.id (fun _ _ => trivial) (const 0))
  exact (h.semidecide neg).congr fun x => by rw [decode_bits]; exact (input_spec _).2.symm

abbrev Chunk (m n : X → ℕ) := Σ x, Fin (m x) × Fin (n x) × Fin (n x)

variable {m n : X → ℕ} {w : (x : X) → Fin (m x) → Mat (n x) ℚ}

def Data (w : (x : X) → Fin (m x) → Mat (n x) ℚ) :=
  C fun z : Chunk m n => w z.1 z.2.1 z.2.2.1 z.2.2.2

theorem Data.entry {Y : Type} [Context Y] {r : Y → X}
    (h : Data w) (hr : Over r) {i : (y : Y) → Fin (m (r y))}
    {j k : (y : Y) → Fin (n (r y))} (hi : M i) (hj : M j) (hk : M k) :
    C fun y => w (r y) (i y) (j y) (k y) :=
  C.restrict h (hr.extend (K := fun x => Fin (m x) × Fin (n x) × Fin (n x))
    (hi.tuple (hj.tuple hk)))

theorem Data.tables (hm : C m) (hn : C n) (h : Data w) :
    C fun x => List.ofFn fun i => rowsOf (w x i) := by
  apply C.ofFn hm
  have a := base (I := fun x => Fin (m x))
  apply C.ofFn (hn.restrict a)
  have b := base (I := fun z : Σ x, Fin (m x) => Fin (n z.1))
  apply C.ofFn (hn.restrict (a.comp b))
  exact h.entry ((a.comp b).comp base) (index.restrict (b.comp base)) (index.restrict base) index

theorem Data.bits (hm : C m) (hn : C n) (h : Data w) (u : ∀ x, 0 < m x)
    (v : ∀ x, 0 < n x) :
    C fun x => (Input.mk (m x) (n x) (u x) (v x) (w x)).bits :=
  ((hm.pair (hn.pair (h.tables hm hn))).lift compSerialize).congr fun x =>
    serialize_raw (Input.mk (m x) (n x) (u x) (v x) (w x))

theorem real_stable [Ground X] {A : (x : X) → Family (m x) (n x)}
    (hm : C m) (hn : C n) (u : ∀ x, 0 < m x) (v : ∀ x, 0 < n x)
    (h : Al fun z : Chunk m n => A z.1 z.2.1 z.2.2.1 z.2.2.2) :
    Semi fun x => UES (A x) := by
  obtain ⟨p,c,e⟩ := h.extract
  let a (x : X) (i : Fin (m x)) : Mat (n x) ℚ := Matrix.of fun j k => p ⟨x,i,j,k⟩
  have ha : Data a := c
  let t (x : X) := Input.mk _ _ (u x) (v x) (a x)
  have eq (x) : (t x).real = A x :=
    funext fun i => Matrix.ext fun j k => e ⟨x,i,j,k⟩
  exact (semi_stable (a := t) (ha.bits hm hn u v)).congr fun x => by rw [eq x]

end SwitchingUES.Supplement.Uniform
