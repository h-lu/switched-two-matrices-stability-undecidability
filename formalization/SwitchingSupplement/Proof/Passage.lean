module

public import SwitchingSupplement.Proof.Restart

/-! Synchronous passage from a displayed configuration to the next instruction, with a uniform bound even on failed runs. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers Turing PartrecToTM2 Relation

variable {R : Work → Work → Prop} {P Q S : Work → Prop} {D F : I → I → Prop}

structure Passage (R : Work → Work → Prop) (P Q : Work → Prop) (D : I → I → Prop) : Prop where
  forward : ∀ w, P w → ∀ y, D w.x y → ∃ z, TransGen R w z ∧ Q z ∧ z.x = y
  bound : ∃ k, ∀ w, P w → ∀ i z, Run R w (i+k) z →
    ∃ y, D w.x y.x ∧ Q y ∧ Run R y i z

theorem cut {w z : Work} {i : ℕ} (h : Run R w (i+1) z) : ∃ u, R w u ∧ Run R u i z := by
  rcases run_split h with e|⟨u,j,r,b,e⟩
  · contradiction
  obtain rfl := Nat.succ.inj e
  exact ⟨u,r,b⟩

theorem one_step (f : ∀ w, P w → ∀ y, D w.x y → ∃ z, R w z ∧ Q z ∧ z.x = y)
    (g : ∀ w, P w → ∀ z, R w z → D w.x z.x ∧ Q z) : Passage R P Q D := by
  constructor
  · intro w hw x hx
    obtain ⟨z,r,hz⟩ := f _ hw _ hx
    exact ⟨_,.single r,hz⟩
  refine ⟨1,fun w hw i z h => ?_⟩
  obtain ⟨u,r,e⟩ := cut h
  exact ⟨_,(g _ hw _ r).1,(g _ hw _ r).2,e⟩

theorem Passage.chain (h : Passage R P Q D) (g : Passage R Q S F)
    {A : I → I → Prop} (e : ∀ x z, A x z ↔ ∃ y, D x y ∧ F y z) : Passage R P S A := by
  constructor
  · intro w hw z b
    obtain ⟨y,d,f⟩ := (e _ _).mp b
    obtain ⟨m,r,u,rfl⟩ := h.forward _ hw _ d
    obtain ⟨n,q,v⟩ := g.forward _ u _ f
    exact ⟨_,r.trans q,v⟩
  obtain ⟨j,h⟩ := h.bound
  obtain ⟨k,g⟩ := g.bound
  refine ⟨k+j,fun w hw i z b => ?_⟩
  rw [← Nat.add_assoc] at b
  obtain ⟨u,d,hq,c⟩ := h _ hw _ _ b
  obtain ⟨v,f,hs,a⟩ := g _ hq _ _ c
  exact ⟨_,(e _ _).mpr ⟨_,d,f⟩,hs,a⟩

theorem Passage.head (h : Passage R Q S F)
    (go : ∀ w, P w → ∃ z, R w z ∧ Q z ∧ z.x = w.x)
    (undo : ∀ w, P w → ∀ z, R w z → Q z ∧ z.x = w.x) :
    Passage R P S F :=
  (one_step (R := R) (P := P) (Q := Q) (D := Eq)
    (fun w hw _ e => e ▸ go w hw)
    (fun w hw z r => ⟨(undo w hw z r).2.symm,(undo w hw z r).1⟩)).chain h (by simp)

variable {u : Prog} {p : ℕ} {s : Point p} {q : ℝ}

theorem command (hu : Computes u) (q : ℝ) (s : Point p) (n : ℕ) :
    Passage (Step u q (Guard s)) (At u n) (At u (issueCmd n).2) (Acts s (issueCmd n).1) := by
  unfold At
  have run := hu n
  generalize init u [n] = cfg at run ⊢
  induction run using ReflTransGen.head_induction_on with
  | refl =>
    exact one_step (fun _ hw _ h => restart_exists hw h q)
      (fun _ hw _ h => restart_only hw h)
  | @head a b h _ ih =>
    apply ih.head
    · intro w hw
      obtain ⟨z,r,g⟩ := hw.advance q h
      exact ⟨z,.inl r,g,(fromDisplay (P := Guard s) hw h (.inl r)).2⟩
    intro w hw z r
    obtain ⟨e,bx⟩ := fromDisplay hw h r
    obtain ⟨v,hv,j⟩ := hw.next e
    obtain rfl := Option.some.inj ((Option.mem_def.mp h).symm.trans hv)
    exact ⟨j,bx⟩

def index (d j : ℕ) := if j = 0 then 2^d else number (d,j,[])

theorem decode_index (d j : ℕ) : decode (index d j) = (d,j,[]) := by
  by_cases h : j = 0
  · simp only [h,index,ite_true,decode_start]
  simp only [index,h,ite_false,decode_number]

theorem line (hu : Computes u) (q : ℝ) (s : Point p) (d j : ℕ) (c : Cmd) (l : List Cmd)
    (n : ℕ) (e : issueCmd n = (c,number (d,j,l))) :
    Passage (Step u q (Guard s)) (At u n) (At u (number (d,j,[]))) (Seq s (c::l)) := by
  induction l generalizing c n with
  | nil =>
    have h := command hu q s n
    rw [e] at h
    rwa [show Seq s [c] = Acts s c by ext; exact single _]
  | cons a l ih =>
    have h := command hu q s n
    rw [e] at h
    have eq : issueCmd (number (d,j,a::l)) = (a,number (d,j,l)) := by
      rw [issueCmd,decode_number]; rfl
    exact h.chain (ih a _ eq) (fun _ _ => Iff.rfl)

theorem row (hu : Computes u) (q : ℝ) (s : Point p) (d j : ℕ) :
    Passage (Step u q (Guard s)) (At u (index d j)) (At u (index d (j+1))) (Seq s (block d j)) := by
  have h := line hu q s d (j+1) clear (tail d j) (index d j) (by rw [issueCmd,decode_index]; rfl)
  exact h

end SwitchingUES.Supplement.Scanner
