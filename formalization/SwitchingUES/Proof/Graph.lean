module

public import SwitchingUES.Proof.Model

/-! The nested test graph of §4. Work includes the control stack and history. Stack arguments exchange places on calls and returns. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}

/-- Length digits, also used for the two signs of the return stack. -/
structure Digits (H : Type) where
  one : H → H
  mark : H → H
  one_inj : Function.Injective one
  mark_inj : Function.Injective mark
  sep : ∀ a b, one a ≠ mark b

/-- Backward uniqueness is required even on uninitialized records. -/
structure Machine (W : Type) where
  start : W → W
  step : W → W → Prop
  start_inj : Function.Injective start
  undo : ∀ {u v w}, step u w → step v w → u = v

inductive Run (R : W → W → Prop) (w : W) : ℕ → W → Prop
| zero : Run R w 0 w
| next {n u v} : Run R w n u → R u v → Run R w (n+1) v

def Stops (M : Machine W) (t : ℕ) : Prop :=
  ∀ {n w v}, Run M.step (M.start w) n v → n ≤ t

def Continues (M : Machine W) : Prop :=
  ∀ w, ∃ f : ℕ → W, f 0 = M.start w ∧ ∀ n, M.step (f n) (f (n+1))

inductive Node (H W : Type)
| E : H → H → H → W → Node H W
| L : H → H → H → W → Node H W
| P : H → H → H → W → Node H W
| D : H → H → H → W → Node H W
| Q : H → H → H → W → Node H W
| X : H → H → H → W → Node H W

open Node

inductive Edge (d : Digits H) (M : Machine W) : Node H W → Node H W → Prop
| reserve (a b r w) : Edge d M (E (d.one a) b r w) (L a (d.mark b) r (M.start w))
| cross (a b r w) : Edge d M (L (d.mark a) b r w) (D (d.mark a) b r w)
| push (a b r) {w v} (h : M.step w v) :
    Edge d M (L (d.one a) b r w) (P a (d.one b) r v)
| call (a b r w) : Edge d M (P a (d.one b) r w) (E (d.one b) a (d.one r) w)
| ret (a b r w) : Edge d M (X (d.one b) a (d.one r) w) (L a (d.one b) r w)
| revCall (a b r w) : Edge d M (D a (d.one b) r w) (E (d.one b) a (d.mark r) w)
| back (a b r w) : Edge d M (X (d.one b) a (d.mark r) w) (Q a (d.one b) r w)
| pop (a b r) {w v} (h : M.step w v) :
    Edge d M (Q a (d.one b) r v) (D (d.one a) b r w)
| restore (a b r w) : Edge d M (D a (d.mark b) r (M.start w)) (X (d.one a) b r w)

def Endless {V : Type} (R : V → V → Prop) : Prop :=
  ∃ f : ℕ → V, ∀ n, R (f n) (f (n+1))

variable {d : Digits H} {M : Machine W} {a b r : H} {w : W} {S : Node H W → Prop}

/-- All nodes on an infinite path form such a set. -/
def Live (d : Digits H) (M : Machine W) (S : Node H W → Prop) : Prop :=
  ∀ ⦃x⦄, S x → ∃ y, Edge d M x y ∧ S y

namespace Live
variable (h : Live d M S)
include h

theorem entry (hx : S (E a b r w)) :
    ∃ u, a = d.one u ∧ S (L u (d.mark b) r (M.start w)) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e
  exact ⟨_, rfl, hy⟩

theorem loop (hx : S (L a b r w)) :
    (∃ u, a = d.mark u ∧ S (D a b r w)) ∨
    (∃ u v, a = d.one u ∧ M.step w v ∧ S (P u (d.one b) r v)) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e with
  | cross => exact .inl ⟨_, rfl, hy⟩
  | push _ _ _ hw => exact .inr ⟨_, _, rfl, hw, hy⟩

theorem call (hx : S (P a b r w)) :
    (∃ u, b = d.one u) ∧ S (E b a (d.one r) w) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e
  exact ⟨⟨_, rfl⟩, hy⟩

theorem down (hx : S (D a b r w)) :
    (∃ u, b = d.one u ∧ S (E b a (d.mark r) w)) ∨
    (∃ u v, b = d.mark u ∧ w = M.start v ∧ S (X (d.one a) u r v)) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e with
  | revCall => exact .inl ⟨_, rfl, hy⟩
  | restore => exact .inr ⟨_, _, rfl, rfl, hy⟩

theorem pop (hx : S (Q a b r w)) :
    ∃ u v, b = d.one u ∧ M.step v w ∧ S (D (d.one a) u r v) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e with
  | pop _ _ _ hw => exact ⟨_, _, rfl, hw, hy⟩

theorem exit (hx : S (X a b r w)) :
    (∃ u, a = d.one u) ∧
    ((∃ z, r = d.one z ∧ S (L b a z w)) ∨ (∃ z, r = d.mark z ∧ S (Q b a z w))) := by
  obtain ⟨_, e, hy⟩ := h hx
  cases e with
  | ret => exact ⟨⟨_, rfl⟩, .inl ⟨_, rfl, hy⟩⟩
  | back => exact ⟨⟨_, rfl⟩, .inr ⟨_, rfl, hy⟩⟩

theorem plus (hx : S (X a b (d.one r) w)) : S (L b a r w) := by
  rcases (h.exit hx).2 with ⟨z, e, hy⟩ | ⟨z, e, -⟩
  · rwa [d.one_inj e]
  · exact False.elim (d.sep _ _ e)

theorem minus (hx : S (X a b (d.mark r) w)) : S (Q b a r w) := by
  rcases (h.exit hx).2 with ⟨z, e, -⟩ | ⟨z, e, hy⟩
  · exact False.elim (d.sep _ _ e.symm)
  · rwa [d.mark_inj e]

end Live

end SwitchingUES.Registers
