module

public import SwitchingUES.Proof.Scan

/-! A single initialized runtime bound for every incoming comparison register and every history. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


variable {u : Prog} {s : ℝ} {w v : Work} {e j n : ℕ}

def Bounded (u : Prog) (s : ℝ) (w : Work) (n : ℕ) : Prop :=
  ∀ ⦃i z⦄, Run (step u s) w i z → i ≤ n

theorem run_split {W : Type} {R : W → W → Prop} {a b : W} {i : ℕ}
    (h : Run R a i b) :
    i = 0 ∨ ∃ v j, R a v ∧ Run R v j b ∧ i = j+1 := by
  induction h with
  | zero => exact .inl rfl
  | @next n x y hx h ih =>
    right
    rcases ih with hn | ⟨v,j,hv,hx',rfl⟩
    · subst n
      cases hx
      exact ⟨_,_,h,.zero,rfl⟩
    · exact ⟨_,_,hv,hx'.next h,rfl⟩

theorem bound_succ (hp : ∀ z, step u s w z → Bounded u s z n) :
    Bounded u s w (n+1) := by
  intro i z hi
  rcases run_split hi with rfl | ⟨v,j,hv,hj,rfl⟩
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (hp _ hv hj)

theorem clock {c : Config} (u : Prog) (s : ℝ)
    (ht : (StateTransition.eval (TM2.step tr) c).Dom) :
    ∃ n, ∀ w, Displays u c w → Bounded u s w n := by
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp ht
  obtain ⟨hr,he⟩ := StateTransition.mem_eval.mp hx
  clear ht hx
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0,fun w hw i z hi => ?_⟩
    rcases run_split hi with rfl | ⟨v,j,hv,_,_⟩
    · exact le_rfl
    · obtain ⟨_,hc,_⟩ := hw.next hv
      rw [he] at hc
      contradiction
  | @head a b h _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,fun w hw => bound_succ fun z hz => ?_⟩
    obtain ⟨c',hc',hd⟩ := hw.next hz
    obtain rfl := Option.some.inj ((Option.mem_def.mp h).symm.trans hc')
    exact hn _ hd

theorem initialized_bound
    (ht : (StateTransition.eval (TM2.step tr) (init u [2^e])).Dom) :
    ∃ t, Stops (machine u (point e)) t := by
  obtain ⟨k,hk⟩ := clock u (point e) ht
  have h : ∀ n j w, j + n = e → Scan u j w → Bounded u (point e) w (k+1+n) := by
    intro n
    induction n with
    | zero =>
      intro j w he hw
      simp only [Nat.add_zero] at he
      subst j
      apply bound_succ
      intro z hz
      exact hk _ ((hw.next le_rfl hz).resolve_left (fun h => (lt_irrefl _) h.1)).2
    | succ n ih =>
      intro j w he hw
      apply bound_succ
      intro z hz
      exact ih (j+1) _ (by omega)
        ((hw.next (by omega : j ≤ e) hz).resolve_right (fun h => by have := h.1; omega)).2
  exact ⟨k+1+e,fun {_ w _} hrun => h e 0 _ (Nat.zero_add _) (scan_zero u w) hrun⟩

def Survives (u : Prog) (e : ℕ) (w : Work) : Prop :=
  (∃ j ≤ e, Scan u j w) ∨
  ∃ c : Config, Displays u c w ∧ ¬ (StateTransition.eval (TM2.step tr) c).Dom

theorem survives_next
    (ht : ¬ (StateTransition.eval (TM2.step tr) (init u [2^e])).Dom)
    (hw : Survives u e w) : ∃ z, step u (point e) w z ∧ Survives u e z := by
  rcases hw with ⟨j,hj,h⟩ | ⟨c,h,hc⟩
  · obtain ⟨z,hz⟩ := h.advance hj
    refine ⟨z,hz,?_⟩
    rcases h.next hj hz with ⟨lt,h'⟩ | ⟨_,h'⟩
    · exact .inl ⟨_,lt,h'⟩
    · exact .inr ⟨_,h',ht⟩
  · cases he : TM2.step tr c with
    | none =>
      exact False.elim (hc (Part.dom_iff_mem.mpr ⟨c,StateTransition.mem_eval.mpr ⟨.refl,he⟩⟩))
    | some d =>
      obtain ⟨z,hz,hd⟩ := h.advance (point e) he
      refine ⟨z,hz,.inr ⟨d,hd,fun h' => hc ?_⟩⟩
      obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h'
      obtain ⟨hr,hf⟩ := StateTransition.mem_eval.mp hx
      exact Part.dom_iff_mem.mpr ⟨x,StateTransition.mem_eval.mpr ⟨.head he hr,hf⟩⟩

theorem initialized_infinite
    (ht : ¬ (StateTransition.eval (TM2.step tr) (init u [2^e])).Dom) :
    Continues (machine u (point e)) := by
  intro w
  let B := {v : Work // Survives u e v}
  have h : ∀ b : B, ∃ c : B, step u (point e) b.val c.val := by
    intro b
    obtain ⟨z,hz,h'⟩ := survives_next ht b.property
    exact ⟨⟨z,h'⟩,hz⟩
  choose g hg using h
  let b : B := ⟨start u w,.inl ⟨0,Nat.zero_le _,scan_zero u w⟩⟩
  refine ⟨fun n => (g^[n] b).val,rfl,fun n => ?_⟩
  change step u (point e) (g^[n] b).val (g^[n+1] b).val
  rw [Function.iterate_succ_apply']
  exact hg _

theorem graph_reduction :
    ∃ u : Prog, ∀ p : Code × ℕ,
      Endless (Edge digits (machine u (midpoint p : ℝ))) ↔ ¬ (p.1.eval p.2).Dom := by
  obtain ⟨u,hu⟩ := interpreter
  refine ⟨u,fun p => ?_⟩
  rw [point_eq, ← printed_pow, ← hu]
  constructor
  · intro h ht
    obtain ⟨_,hs⟩ := initialized_bound ht
    exact hs.blocks digits h
  · exact fun ht => (initialized_infinite ht).path digits bottom ones blank

end SwitchingUES.Registers
