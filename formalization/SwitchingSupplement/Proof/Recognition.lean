module

public import SwitchingSupplement.Proof.Passage

/-! The initialized run alternative, followed by the verified arbitrary-entry recursion of the nested test graph. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers Turing PartrecToTM2 Relation

def Limited (R : Work → Work → Prop) (P : Work → Prop) :=
  ∃ n : ℕ, ∀ w, P w → ∀ i z, Run R w i z → i ≤ n

variable {R : Work → Work → Prop} {P Q : Work → Prop} {D : I → I → Prop}

theorem ceiling (n : ℕ) (h : ∀ w, P w → ∀ i z, Run R w (i+n) z → False) : Limited R P := by
  refine ⟨n,fun w hw i z r => le_of_not_gt fun lt => ?_⟩
  exact h _ hw (i-n) z (by rwa [Nat.sub_add_cancel lt.le])

theorem stop (h : Passage R P Q D) (a : ∀ x y, ¬D x y) : Limited R P := by
  obtain ⟨n,h⟩ := h.bound
  apply ceiling n
  intro w hw i z r
  obtain ⟨y,g,_⟩ := h _ hw _ _ r
  exact a _ _ g

theorem prior (h : Passage R P Q D) (a : Limited R Q) : Limited R P := by
  obtain ⟨n,h⟩ := h.bound
  obtain ⟨k,a⟩ := a
  apply ceiling (k+1+n)
  intro w hw i z r
  rw [← Nat.add_assoc] at r
  obtain ⟨y,_,hy,b⟩ := h _ hw _ _ r
  have := a _ hy _ _ b
  omega

theorem one_prior (a : Limited R Q) (h : ∀ w, P w → ∀ z, R w z → Q z) : Limited R P := by
  obtain ⟨k,a⟩ := a
  refine ⟨k+1,fun w hw i z r => ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨u,r,b⟩ := cut r
    exact Nat.succ_le_succ (a _ (h w hw _ r) _ _ b)

variable {u : Prog} {d : ℕ} {s : Point (d+1)}

abbrev move (u : Prog) {d : ℕ} (s : Point (d+1)) := Step u (point d) (Guard s)

theorem limited (hu : Computes u) (hs : s ∈ cube (d+1)) (h : s ∉ universalClosed d) :
    ∃ k, Stops (engine u (point d) (Guard s)) k := by
  obtain ⟨j,hj⟩ := blocked hs h
  have b : Limited (move u s) (At u (index d j)) := stop (row hu _ _ _ _) hj
  have a : Limited (move u s) (At u (index d 0)) := by
    clear hj
    induction j with
    | zero => exact b
    | succ j ih => exact ih (prior (row hu _ _ _ j) b)
  have start : ∀ m n, n+m = d → Limited (move u s) (Scan u n) := by
    intro m
    induction m with
    | zero =>
      rintro n rfl
      apply one_prior a
      intro w hw z h
      exact ((hw.next le_rfl (fromScan hw h)).resolve_left (by omega)).2
    | succ m ih =>
      intro n hn
      apply one_prior (ih (n+1) (by omega))
      intro w hw z h
      exact ((hw.next (show n ≤ d by omega) (fromScan hw h)).resolve_right
        (by intro g; have := g.1; omega)).2
  obtain ⟨k,hk⟩ := start d 0 (Nat.zero_add _)
  exact ⟨k,fun {_ w _} r => hk _ (scan_zero u w) _ _ r⟩

theorem open_run (hu : Computes u) (hs : s ∈ cube (d+1)) (h : s ∈ universalClosed d) :
    Continues (engine u (point d) (Guard s)) := by
  intro w
  let Future (a : Work) := ∃ j b, ReflTransGen (move u s) a b ∧ At u (index d j) b
  have next {a} (ha : Future a) : ∃ z, move u s a z ∧ Future z := by
    obtain ⟨j,b,r,hb⟩ := ha
    rcases r.cases_head with rfl|⟨z,c,g⟩
    · obtain ⟨x,hx⟩ := across hs h j a.x
      obtain ⟨b,r,g,_⟩ := (row hu (point d) s d j).forward a hb x hx
      obtain ⟨z,c,r⟩ := TransGen.head'_iff.mp r
      exact ⟨_,c,j+1,b,r,g⟩
    exact ⟨z,c,j,b,g,hb⟩
  have init (m n : ℕ) (e : n+m = d) (a : Work) (ha : Scan u n a) : Future a := by
    induction m generalizing n a with
    | zero =>
      obtain ⟨z,hr⟩ := ha.advance (show n ≤ d by omega)
      have v := (ha.next (show n ≤ d by omega) hr).resolve_left (by intro w; have := w.1; omega)
      exact ⟨0,z,.single (.inl hr),v.2⟩
    | succ m ih =>
      obtain ⟨z,hr⟩ := ha.advance (show n ≤ d by omega)
      have v := (ha.next (show n ≤ d by omega) hr).resolve_right (by intro w; have := w.1; omega)
      obtain ⟨j,b,r,g⟩ := ih (n+1) (by omega) z v.2
      exact ⟨j,b,.head (.inl hr) r,g⟩
  have go (b : {a // Future a}) : ∃ c : {a // Future a}, move u s b.val c.val := by
    obtain ⟨z,hz,g⟩ := next b.property
    exact ⟨⟨z,g⟩,hz⟩
  choose f hf using go
  let a : {a // Future a} := ⟨_,init d 0 (Nat.zero_add _) _ (scan_zero u w)⟩
  refine ⟨fun n => (f^[n] a).val,rfl,fun n => ?_⟩
  change move u s (f^[n] a).val (f^[n+1] a).val
  rw [Function.iterate_succ_apply']
  exact hf _

theorem recognizes (hu : Computes u) (hs : s ∈ cube (d+1)) :
    Endless (Edge digits (engine u (point d) (Guard s))) ↔ s ∈ universalClosed d :=
  ⟨fun a => Classical.byContradiction fun h => Stops.blocks (M := engine u (point d) (Guard s)) (limited hu hs h).choose_spec digits a,
    fun h => (open_run hu hs h).path digits bottom ones blank⟩

end SwitchingUES.Supplement.Scanner
