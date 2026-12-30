module

public import SwitchingUES.Proof.Bodies

/-! No infinite path from any node under a uniform bound at initialization. An unmatched exit would force arbitrarily many leading units on later exits. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}

open Node Function
variable {d : Digits H} {M : Machine W} {a b r : H} {w : W}
    {S : Node H W → Prop} {k t n : ℕ}

/-- Existence of a live exit with at least n leading units. The tail is arbitrary. -/
def Big (d : Digits H) (S : Node H W → Prop) (n : ℕ) : Prop :=
  ∃ a b r w, S (X (d.one^[n] a) b r w)

namespace Live
variable (h : Live d M S) (hs : Stops M t)
include h hs

theorem rewind (hx : S (D a b r w)) :
    ∃ j ≤ t+1, (∃ u, b = d.counter j u) ∧ ∃ u v, S (X (d.one (d.one^[j] a)) u r v) := by
  suffices key : ∀ i : ℕ, ∀ ⦃x y z⦄, S (D x (d.counter i y) r z) →
      ∃ v, S (X (d.one (d.one^[i] x)) y r v) by
    rcases h.down hx with ⟨_, _, he⟩ | ⟨u, v, rfl, _, hy⟩
    · obtain ⟨j, hj, u, rfl⟩ := (h.entry_bound hs he).2
      exact ⟨j, hj, ⟨u, rfl⟩, u, key j hx⟩
    · exact ⟨0, Nat.zero_le _, ⟨u, rfl⟩, _, _, hy⟩
  intro i
  induction i with
  | zero =>
    intro x y z hd
    rcases h.down hd with ⟨_, eq, -⟩ | ⟨_, v, eq, _, hy⟩
    · exact False.elim (d.sep _ _ eq.symm)
    · rw [d.mark_inj eq]
      exact ⟨v, hy⟩
  | succ i ih =>
    intro x y z hd
    rcases h.down hd with ⟨_, _, he⟩ | ⟨_, _, eq, -⟩
    · obtain ⟨u, v, eq, _, hv⟩ := h.pop (h.minus (h.entry_bound hs he).1)
      rw [Digits.succ] at eq
      rw [← d.one_inj eq] at hv
      exact ih hv
    · rw [Digits.succ] at eq
      exact False.elim (d.sep _ _ eq)

theorem grow_down (hx : S (D a (d.one^[n] b) r w)) : n ≤ t+1 ∧ Big d S (n+1) := by
  obtain ⟨j, hj, ⟨_, eq⟩, u, v, hv⟩ := h.rewind hs hx
  have hnj := Digits.bound eq.symm
  refine ⟨hnj.trans hj, d.one^[j-n] a, u, r, v, ?_⟩
  rwa [iterate_succ_apply', ← iterate_add_apply, Nat.add_sub_of_le hnj]

theorem grow_loop (hx : S (L a (d.one^[n] b) r w)) : n ≤ t+1 ∧ Big d S (n+1) := by
  let F (j : ℕ) := ∃ u v, S (L u (d.one^[j] (d.one^[n] b)) r v)
  have cap : ∀ j, F j → j ≤ t+1 := by
    rintro j ⟨u, v, hu⟩
    rcases h.loop hu with ⟨_, _, hd⟩ | ⟨_, _, _, _, hp⟩
    · exact (h.grow_down hs hd).1
    · obtain ⟨k, hk, y, ey⟩ := (h.entry_bound hs (h.call hp).2).2
      rw [← iterate_succ_apply' d.one j] at ey
      exact Nat.le_of_succ_le ((Digits.bound ey.symm).trans hk)
  obtain ⟨j, ⟨u, v, hu⟩, maximal⟩ := maximalNat (P := F) ⟨_, _, hx⟩ cap
  rcases h.loop hu with ⟨_, _, hd⟩ | ⟨_, _, _, _, hp⟩
  · rw [← iterate_add_apply, Nat.add_comm j n, iterate_add_apply] at hd
    exact h.grow_down hs hd
  · exact False.elim (maximal ⟨_, _, by
      rw [iterate_succ_apply']
      exact h.plus (h.entry_bound hs (h.call hp).2).1⟩)

theorem grow_exit (hx : Big d S n) : n ≤ t+2 ∧ Big d S (n+1) := by
  obtain ⟨a,b,r,w,hx⟩ := hx
  rcases (h.exit hx).2 with ⟨_, _, hl⟩ | ⟨s, _, hq⟩
  · obtain ⟨hn, h'⟩ := h.grow_loop hs hl
    exact ⟨by omega, h'⟩
  · obtain ⟨u, _, eq, _, hd⟩ := h.pop hq
    obtain ⟨j, hj, ⟨y, rfl⟩, z, v, hv⟩ := h.rewind hs hd
    rw [← Digits.succ] at eq
    have hn := Digits.bound eq.symm
    refine ⟨by omega, d.one^[j+1-n] b, z, s, v, ?_⟩
    rw [iterate_succ_apply', ← iterate_add_apply, Nat.add_sub_of_le hn]
    exact hv

theorem empty (x : Node H W) (hx : S x) : False := by
  have someBig : Big d S 0 := by
    cases x with
    | X => exact ⟨_, _, _, _, hx⟩
    | E => exact ⟨_, _, _, _, (h.entry_bound hs hx).1⟩
    | P => exact ⟨_, _, _, _, (h.entry_bound hs (h.call hx).2).1⟩
    | D =>
      obtain ⟨_, _, _, _, _, hy⟩ := h.rewind hs hx
      exact ⟨_, _, _, _, hy⟩
    | Q =>
      obtain ⟨_, _, _, _, hd⟩ := h.pop hx
      obtain ⟨_, _, _, _, _, hy⟩ := h.rewind hs hd
      exact ⟨_, _, _, _, hy⟩
    | L a b r w =>
      obtain ⟨_, _, _, _, hy⟩ := (h.grow_loop hs (b := b) (n := 0) hx).2
      exact ⟨_, _, _, _, hy⟩
  have everyBig : ∀ j, Big d S j := by
    intro j
    induction j with
    | zero => exact someBig
    | succ _ ih => exact (h.grow_exit hs ih).2
  exact Nat.not_succ_le_self _ (h.grow_exit hs (everyBig (t+3))).1

end Live

theorem Stops.blocks (hs : Stops M t) (d : Digits H) : ¬ Endless (Edge d M) := by
  rintro ⟨f, hf⟩
  have h : Live d M (fun x => x ∈ Set.range f) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, hf n, n+1, rfl⟩
  exact h.empty hs _ ⟨0, rfl⟩

end SwitchingUES.Registers
