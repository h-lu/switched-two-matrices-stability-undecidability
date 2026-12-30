module

public import SwitchingUES.Proof.Graph

/-! Restoration of nested tests. All assertions apply to arbitrary postfixed sets of nodes. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}

open Node Function
variable {d : Digits H} {M : Machine W} {a b r : H} {w : W}
    {S : Node H W → Prop} {k t n : ℕ}

def Digits.counter (d : Digits H) (n : ℕ) (b : H) := d.one^[n] (d.mark b)

theorem Digits.succ (d : Digits H) (n : ℕ) (b : H) :
    d.counter (n+1) b = d.one (d.counter n b) :=
  iterate_succ_apply' _ _ _

theorem Digits.bound {u v : H} (he : d.counter n u = d.one^[k] v) : k ≤ n := by
  by_contra! h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [iterate_add_apply] at he
  have e := d.one_inj.iterate n he
  cases m with
  | zero => omega
  | succ m =>
    rw [iterate_succ_apply'] at e
    exact d.sep _ _ e.symm

theorem maximalNat {P : ℕ → Prop} (init : P 0) (cap : ∀ i, P i → i ≤ k) :
    ∃ j, P j ∧ ¬ P (j+1) := by
  classical
  refine ⟨Nat.findGreatest P k, Nat.findGreatest_spec (Nat.zero_le _) init, ?_⟩
  exact fun h => (Nat.not_succ_le_self _) (Nat.le_findGreatest (cap _ h) h)

/-- A body with at most k units returns without losing any information. -/
def Returns (d : Digits H) (S : Node H W → Prop) (k : ℕ) : Prop :=
  ∀ ⦃n a b r w⦄, n ≤ k → S (E (d.counter n a) b r w) → S (X (d.counter n a) b r w)

namespace Live
variable (h : Live d M S)
include h

theorem unwind (res : Returns d S k) {v : W} (run : Run M.step (M.start w) n v)
    (hn : n ≤ k) (hx : S (D a (d.counter n b) r v)) :
    S (X (d.one (d.one^[n] a)) b r w) := by
  induction run generalizing a with
  | zero =>
    rcases h.down hx with ⟨u, he, -⟩ | ⟨u, z, he, hz, hy⟩
    · exact False.elim (d.sep _ _ he.symm)
    · rw [d.mark_inj he, M.start_inj hz]
      exact hy
  | @next n u v _ hs ih =>
    rcases h.down hx with ⟨_, _, hy⟩ | ⟨_, _, he, -⟩
    · obtain ⟨z, y, ez, ey, hy'⟩ := h.pop (h.minus (res hn hy))
      rw [Digits.succ] at ez
      rw [← d.one_inj ez, ← M.undo hs ey] at hy'
      exact ih (Nat.le_of_succ_le hn) hy'
    · rw [Digits.succ] at he
      exact False.elim (d.sep _ _ he)

theorem finish (res : Returns d S k)
    (cap : ∀ ⦃j u v⦄, Run M.step (M.start w) j v → a = d.one^[j] u → j ≤ k)
    (hx : S (E (d.one a) b r w)) :
    S (X (d.one a) b r w) ∧ ∃ j ≤ k, ∃ u, a = d.counter j u := by
  obtain ⟨c, ec, hstart⟩ := h.entry hx
  rw [← d.one_inj ec] at hstart
  let F (j : ℕ) := ∃ u v, Run M.step (M.start w) j v ∧ a = d.one^[j] u ∧
    S (L u (d.counter j b) r v)
  have cap' : ∀ i, F i → i ≤ k := by
    rintro i ⟨_, _, h₁, h₂, -⟩
    exact cap h₁ h₂
  obtain ⟨j, ⟨u, v, run, eu, hu⟩, maximal⟩ :=
    maximalNat (P := F) ⟨_, _, .zero, rfl, hstart⟩ cap'
  rcases h.loop hu with ⟨y, rfl, hd⟩ | ⟨y, z, rfl, hs, hp⟩
  · have hj := cap run eu
    exact ⟨eu.symm ▸ h.unwind res run hj hd, j, hj, _, eu⟩
  · have hj : j + 1 ≤ k := cap (run.next hs) (u := y) eu
    have he := (h.call hp).2
    rw [← d.succ] at he
    exact False.elim (maximal ⟨_, _, run.next hs, eu, h.plus (res hj he)⟩)

theorem returns (k : ℕ) : Returns d S k := by
  induction k with
  | zero =>
    intro n a b r w hn hx
    obtain rfl := Nat.eq_zero_of_le_zero hn
    obtain ⟨_, he, -⟩ := h.entry hx
    exact False.elim (d.sep _ _ he.symm)
  | succ k ih =>
    intro n a b r w hn hx
    cases n with
    | zero =>
      obtain ⟨_, he, -⟩ := h.entry hx
      exact False.elim (d.sep _ _ he.symm)
    | succ n =>
      rw [Digits.succ] at hx ⊢
      exact (h.finish ih (fun _ _ _ _ he => (Digits.bound he).trans
        (Nat.le_of_succ_le_succ hn)) hx).1

theorem entry_bound (hs : Stops M t) (hx : S (E a b r w)) :
    S (X a b r w) ∧ ∃ n ≤ t+1, ∃ u, a = d.counter n u := by
  obtain ⟨u, rfl, -⟩ := h.entry hx
  obtain ⟨hx', j, hj, v, rfl⟩ :=
    h.finish (h.returns t) (fun _ _ _ run _ => hs run) hx
  exact ⟨hx', j+1, Nat.succ_le_succ hj, v, (d.succ j v).symm⟩

end Live
end SwitchingUES.Registers
