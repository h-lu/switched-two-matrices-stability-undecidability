/- Copyright 2026 Haibo Lu. Apache-2.0.
Adapted from FeedbackRates/Proofs/Effective.lean at df0e8ea7b7e2541a6f7303ec32ec66c5ab12efbb.
Local changes: narrowed dependencies and retained the needed computational rules. See proof-run/licenses/. -/
module

public import SwitchingUES.Proof.Reuse.FractionCode

/-!
# Closure rules for finite computations and bounded quantifiers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
variable {X Y Z W : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]
  {p q : X → Prop} {f : X → Y} {u v : X → ℕ}

attribute [fun_prop] Computable ComputablePred
attribute [fun_prop] Computable.id Computable.comp Computable.const Computable.fst
  Computable.snd Computable.pair Computable.unpair Eff.and Eff.or Eff.pull Eff.choose
  ComputablePred.not Eff.of_bool Eff.comp_pack Eff.comp_rat

@[fun_prop] theorem eq {g : X → Y} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun x => f x = g x :=
  pull (Primrec.eq (α := Y)).computablePred (hf.pair hg)

@[fun_prop] theorem impl (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => (p x → q x) :=
  (Eff.or hp.not hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

@[fun_prop] theorem computableDecide [DecidablePred p] (hp : ComputablePred p) :
    Computable fun x => decide (p x) := hp.decide

@[fun_prop] theorem natAdd (hu : Computable u) (hv : Computable v) :
    Computable fun x => u x + v x := Primrec.nat_add.to_comp.comp hu hv

@[fun_prop] theorem natMul (hu : Computable u) (hv : Computable v) :
    Computable fun x => u x * v x := Primrec.nat_mul.to_comp.comp hu hv

@[fun_prop] theorem natSub (hu : Computable u) (hv : Computable v) :
    Computable fun x => u x - v x := Primrec.nat_sub.to_comp.comp hu hv

@[fun_prop] theorem natMod (hu : Computable u) (hv : Computable v) :
    Computable fun x => u x % v x := Primrec.nat_mod.to_comp.comp hu hv

@[fun_prop] theorem natMax (hu : Computable u) (hv : Computable v) :
    Computable fun x => max (u x) (v x) := Primrec.nat_max.to_comp.comp hu hv

@[fun_prop] theorem natPair (hu : Computable u) (hv : Computable v) :
    Computable fun x => Nat.pair (u x) (v x) := Primrec₂.natPair.to_comp.comp hu hv

@[fun_prop] theorem natLt (hu : Computable u) (hv : Computable v) :
    ComputablePred fun x => u x < v x := pull Primrec.nat_lt.computablePred (hu.pair hv)

@[fun_prop] theorem natPow (hu : Computable u) (hv : Computable v) :
    Computable fun x => u x ^ v x := by
  have step : Computable₂ (fun x (a : ℕ × ℕ) => a.2*u x) := by unfold Computable₂; fun_prop
  refine (hv.nat_rec (const 1) step).of_eq (fun x => ?_)
  induction v x <;> simp [*,pow_succ]

@[fun_prop] theorem len {l : X → List Y} (h : Computable l) :
    Computable fun x => (l x).length := Primrec.list_length.to_comp.comp h

@[fun_prop] theorem get {l : X → List Y} (h : Computable l) (hu : Computable u) :
    Computable fun x => (l x)[u x]? := Primrec.list_getElem?.to_comp.comp h hu

@[fun_prop] theorem getD {l : X → Option Y} (h : Computable l) (hf : Computable f) :
    Computable fun x => (l x).getD (f x) := Primrec.option_getD.to_comp.comp h hf

@[fun_prop] theorem cons {l : X → List Y} (hf : Computable f) (h : Computable l) :
    Computable fun x => f x :: l x := Primrec.list_cons.to_comp.comp hf h

@[fun_prop] theorem append {l r : X → List Y} (h : Computable l) (b : Computable r) :
    Computable fun x => l x ++ r x := Primrec.list_append.to_comp.comp h b

@[fun_prop] theorem listRange (h : Computable u) :
    Computable fun x => List.range (u x) := Primrec.list_range.to_comp.comp h


theorem recur {a : X → ℕ → Y} {step : X × ℕ × Y → Y}
    (hu : Computable u) (hz : Computable fun x => a x 0) (hs : Computable step)
    (e : ∀ x n, a x (n+1) = step (x,n,a x n)) : Computable fun x => a x (u x) := by
  refine (hu.nat_rec hz hs.to₂).of_eq fun x => ?_
  induction u x with
  | zero => rfl
  | succ n ih => simp only [ih,e]

theorem fold {l : X → List Z} {g : X → Y → Z → Y}
    (hl : Computable l) (hf : Computable f)
    (hg : Computable fun x : X × Y × Z => g x.1 x.2.1 x.2.2) :
    Computable fun x => (l x).foldl (g x) (f x) := by
  let step (t : X × ℕ × Y) : Y := Option.casesOn ((l t.1)[t.2.1]?) t.2.2 (g t.1 t.2.2)
  have hs : Computable step :=
    Computable.option_casesOn (get (hl.comp fst) (fst.comp snd)) (snd.comp snd)
      (hg.comp ((fst.comp fst).pair (((snd.comp snd).comp fst).pair snd)))
  have h := recur (a := fun x n => ((l x).take n).foldl (g x) (f x))
    (len hl) (by simpa) hs
  refine (h (fun x n => ?_)).of_eq fun x => by simp
  rw [List.take_add_one,List.foldl_append]
  unfold step
  dsimp only
  cases (l x)[n]? <;> rfl

theorem map {l : X → List Z} {g : X → Z → Y}
    (hl : Computable l) (hg : Computable fun x : X × Z => g x.1 x.2) :
    Computable fun x => (l x).map (g x) := by
  have e (x : X) (s : List Y) (t : List Z) :
      t.foldl (fun b a => b ++ [g x a]) s = s ++ t.map (g x) := by
    induction t generalizing s <;> simp [*]
  exact (fold (g := fun x b a => b ++ [g x a]) hl (const [])
    (append (fst.comp snd) (cons (hg.comp (fst.pair (snd.comp snd))) (const [])))).of_eq
      fun x => by simp [e]

theorem all_lt {r : X → ℕ → Prop} (hu : Computable u)
    (hr : ComputablePred fun x : X × ℕ => r x.1 x.2) :
    ComputablePred fun x => ∀ i < u x, r x i := by
  classical
  let a (x : X) (n : ℕ) := decide (∀ i < n, r x i)
  have h : Computable fun x => a x (u x) := by
    refine recur hu (by simpa [a] using (const (α := X) true))
      (Primrec.and.to_comp.comp (snd.comp snd) (hr.decide.comp (fst.pair (fst.comp snd)))) ?_
    intro x n
    simp only [a,Nat.forall_lt_succ_right ]
    exact Bool.eq_iff_iff.mpr (by simp)
  exact (of_bool h).of_eq fun x => by simp [a]

theorem ex_lt {r : X → ℕ → Prop} (hu : Computable u)
    (hr : ComputablePred fun x : X × ℕ => r x.1 x.2) :
    ComputablePred fun x => ∃ i < u x, r x i :=
  (all_lt (r := fun x i => ¬ r x i) hu hr.not).not.of_eq fun _ => by simp

theorem all_mem {l : X → List Y} {r : X → Y → Prop} (hl : Computable l)
    (hr : ComputablePred fun x : X × Y => r x.1 x.2) :
    ComputablePred fun x => ∀ i ∈ l x, r x i := by
  classical
  have b := map (g := fun x y => decide (r x y)) hl hr.decide
  have t := Primrec.list_all (p := fun _ (b : Bool) => b) (Primrec.id (α := List Bool)) Primrec.snd
  exact (of_bool (t.to_comp.comp b)).of_eq fun _ => by simp

theorem ex_mem {l : X → List Y} {r : X → Y → Prop} (hl : Computable l)
    (hr : ComputablePred fun x : X × Y => r x.1 x.2) :
    ComputablePred fun x => ∃ i ∈ l x, r x i :=
  (all_mem (r := fun x i => ¬ r x i) hl hr.not).not.of_eq fun _ => by simp

end Eff
end FeedbackProof
end
