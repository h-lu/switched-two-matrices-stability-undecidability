module

public import SwitchingSupplement.Proof.IndexCode

/-! Uniform sign determination on a finite real root set by two queries per constraint. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open FeedbackProof FeedbackProof.Eff Computable

def liftClause (i : ℕ) (v : Env) (c : Clause RP) : Clause UP :=
  c.map fun r => (r.1,up i v r.2)

open scoped Classical in
def weight (i : ℕ) (v : Env) (f : RP) (c : Clause RP) (p : RP) : ℚ :=
  ∑ x ∈ roots (up i v f), if Holds (value x) (liftClause i v c)
    then value x (up i v p) else 0

def mix (b : Bool) (l r : Chart) :=
  if b then subC l r else mulC (fixed (1/2)) (addC l r)

def firstTerm (t : Bool × RP) (p : RP) := if t.1 then p else times t.2 p
def secondTerm (t : Bool × RP) (p : RP) := times (sqr t.2) p

def queryCode (i : ℕ) (f p : RP) :=
  mulC (result i f (times (dx i f) p)) (fixed (1/2))

def countCode (i : ℕ) (f : RP) : Clause RP → RP → Chart
  | [], p => queryCode i f p
  | t::c, p => mix t.1 (countCode i f c (firstTerm t p)) (countCode i f c (secondTerm t p))

theorem weight_step (i : ℕ) (v : Env) (f p : RP) (t : Bool × RP) (c : Clause RP) :
    weight i v f (t::c) p =
    let a := weight i v f c (firstTerm t p)
    let b := weight i v f c (secondTerm t p)
    if t.1 then a - b else (1/2)*(a + b) := by
  classical
  obtain ⟨_|_,q⟩ := t <;>
    simp only [weight,liftClause,List.map_cons,holds_cons,Bool.false_eq_true,ite_false,ite_true,
      firstTerm,secondTerm,up_times,up_sqr,value,Polynomial.eval_mul,Polynomial.eval_pow,
      sg_mul,sg_pow,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;>
    rcases lt_trichotomy ((up i v q).eval x) 0 with a|a|a
  · norm_num [sg_neg a]
    split <;> simp
  · norm_num [a]
  · norm_num [sg_pos a]
    ring
  · norm_num [sg_neg a]
  · norm_num [a]
  norm_num [sg_pos a]

theorem count_spec (i : ℕ) (v : Env) (f : RP) (c : Clause RP) (p : RP) :
    Shows v (countCode i f c p) (weight i v f c p) := by
  induction c generalizing p with
  | nil =>
    have q := (result_spec i v f (times (dx i f) p)).mul (shows_fixed (a := 1/2))
    rw [up_times,up_dx,← div_eq_mul_one_div,query] at q
    simpa [countCode,queryCode,weight,liftClause,Holds,value] using q
  | cons t c ih =>
    rw [countCode,weight_step]
    dsimp only
    unfold mix
    split
    · exact (ih _).sub (ih _)
    exact shows_fixed.mul ((ih _).add (ih _))

theorem weight_pos (i : ℕ) (v : Env) (f : RP) (c : Clause RP) :
    0 < weight i v f c (lit 1) ↔ ∃ x ∈ roots (up i v f), Holds (value x) (liftClause i v c) := by
  classical
  simp only [weight,up_lit,Rat.cast_one,map_one,value,Polynomial.eval_one,sg_one]
  constructor
  · intro h
    by_contra! e
    exact h.ne' (Finset.sum_eq_zero fun x hx => by simp [show ¬Holds (value x) _ from e x hx])
  rintro ⟨x,hx,h⟩
  apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
  exact ⟨x,hx,by rw [ite_eq_left h]; norm_num⟩

section
variable {Z : Type} [Primcodable Z] {j : Z → ℕ} {b : Z → Bool}
  {u w : Z → RP} {a : Z → Bool × RP} {l r : Z → Chart}

@[fun_prop] theorem cMix (hb : Computable b) (hl : Computable l) (hr : Computable r) :
    Computable fun z => mix (b z) (l z) (r z) := by unfold mix; fun_prop

@[fun_prop] theorem cFirstTerm (ha : Computable a) (hu : Computable u) :
    Computable fun z => firstTerm (a z) (u z) := by unfold firstTerm; fun_prop

@[fun_prop] theorem cSecondTerm (ha : Computable a) (hu : Computable u) :
    Computable fun z => secondTerm (a z) (u z) := by unfold secondTerm; fun_prop

@[fun_prop] theorem cQueryCode (hj : Computable j) (hu : Computable u) (hw : Computable w) :
    Computable fun z => queryCode (j z) (u z) (w z) := by unfold queryCode; fun_prop

abbrev Args := ℕ × RP × Clause RP × RP

theorem cCountArgs : Computable fun z : Args => countCode z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  let top := fun z : Args => (z.2.2.1[0]?).getD (false,[])
  let rest := fun z : Args => z.2.2.1.tail
  have ht : Computable top := by unfold top; fun_prop
  have hr : Computable rest := Primrec.list_tail.to_comp.comp (fst.comp (snd.comp snd))
  apply Programs.forked (fun z : Args => z.2.2.1.length)
    (fun z => decide (z.2.2.1.length = 0)) (fun z => queryCode z.1 z.2.1 z.2.2.2)
    (fun z => (z.1,z.2.1,rest z,firstTerm (top z) z.2.2.2))
    (fun z => (z.1,z.2.1,rest z,secondTerm (top z) z.2.2.2))
    (fun w => mix (top w.1).1 w.2.1 w.2.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
  · rintro ⟨i,f,c,p⟩ h
    simp at h
    subst c
    rfl
  rintro ⟨i,f,_|⟨t,c⟩,p⟩ h
  · simp at h
  exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _,rfl⟩

@[fun_prop] theorem cCountCode {c : Z → Clause RP} (hj : Computable j) (hu : Computable u)
    (hc : Computable c) (hw : Computable w) :
    Computable fun z => countCode (j z) (u z) (c z) (w z) :=
  cCountArgs.comp (hj.pair (hu.pair (hc.pair hw)))

end

end SwitchingUES.Supplement.QE
