module

public import SwitchingUES.Proof.Arbitrary

/-! Building an infinite forward path from genuine infinite initialized runs. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}

open Node Function
variable {d : Digits H} {M : Machine W} {a b r : H} {w : W}
    {S : Node H W → Prop} {k t n : ℕ}

open Relation

theorem endless_of_jumps {V : Type} {R : V → V → Prop} (f : ℕ → V)
    (hf : ∀ n, TransGen R (f n) (f (n+1))) : Endless R := by
  let B := {x : V // ∃ n, ReflTransGen R x (f n)}
  have more : ∀ b : B, ∃ c : B, R b.val c.val := by
    rintro ⟨x, n, hx⟩
    rcases hx.cases_head with rfl | ⟨y, he, hy⟩
    · obtain ⟨y, he, hy⟩ := TransGen.head'_iff.mp (hf n)
      exact ⟨⟨y, n+1, hy⟩, he⟩
    · exact ⟨⟨y, n, hy⟩, he⟩
  choose g hg using more
  let b : B := ⟨f 0, 0, .refl⟩
  exact ⟨fun n => (g^[n] b).val, fun n => by
    change R (g^[n] b).val (g^[n+1] b).val
    rw [iterate_succ_apply']
    exact hg _⟩

namespace Continues
variable (h : Continues M) (d : Digits H)
include h

theorem body (n : ℕ) (hn : 0 < n) (a b r : H) (w : W) :
    ReflTransGen (Edge d M) (E (d.counter n a) b r w) (X (d.counter n a) b r w) := by
  induction n using Nat.strong_induction_on generalizing a b r w with
  | ind n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨f, h0, hf⟩ := h w
    have wrap : ∀ i j : ℕ, i+j ≤ k →
        ReflTransGen (Edge d M)
          (L (d.counter i a) (d.counter j b) r (f j))
          (D (d.counter i a) (d.counter j b) r (f j)) := by
      intro i
      induction i with
      | zero => exact fun j _ => .single (.cross _ _ _ _)
      | succ i hi =>
        intro j hij
        have child := ih (j+1) (by omega) (Nat.succ_pos _)
          b (d.counter i a)
        have first := child (d.one r) (f (j+1))
        have last := child (d.mark r) (f (j+1))
        have middle := hi (j+1) (by omega)
        rw [d.succ j] at first last middle
        rw [Digits.succ]
        exact .head (.push _ _ _ (hf j)) (.head (.call _ _ _ _)
          (first.trans (.head (.ret _ _ _ _) (middle.trans (.head (.revCall _ _ _ _)
            (last.tail (.back _ _ _ _) |>.tail (.pop _ _ _ (hf j))))))))
    have hfull := wrap k 0 (le_refl _)
    rw [h0] at hfull
    rw [d.succ]
    exact .head (.reserve _ _ _ _) (hfull.tail (.restore _ _ _ _))

theorem path (u : H) (hu : d.one u = u) (w : W) : Endless (Edge d M) := by
  obtain ⟨f, _, hf⟩ := h w
  apply endless_of_jumps (fun j => L u (d.counter j u) u (f j))
  intro j
  have child := h.body d (j+1) (Nat.succ_pos _) u u (d.one u) (f (j+1))
  rw [Digits.succ] at child ⊢
  have step := Edge.push (d := d) (M := M) u (d.counter j u) u (hf j)
  rw [hu] at step
  exact .head step (.head' (.call _ _ _ _) (child.tail (.ret _ _ _ _)))

end Continues
end SwitchingUES.Registers
