module

public import SwitchingSupplement.Proof.Sample
public import SwitchingSupplement.Proof.Recursion

/-! A primitive-codable sparse syntax and its real and univariate interpretations. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial FeedbackProof FeedbackProof.Eff Computable

abbrev RP := List (ℚ × List ℕ)
abbrev Env := ℕ → ℝ

def interp {R : Type} [CommRing R] (a : ℚ →+* R) (v : ℕ → R) (p : RP) :=
  (p.map fun r => a r.1 * (r.2.map v).prod).sum

def ev (v : Env) := interp (algebraMap ℚ ℝ) v

def inVar (i : ℕ) (v : Env) (j : ℕ) : UP := if j = i then X else C (v j)

def up (i : ℕ) (v : Env) : RP → UP := interp (C.comp (algebraMap ℚ ℝ)) (inVar i v)

def lit (q : ℚ) : RP := [(q,[])]
def vr (i : ℕ) : RP := [(1,[i])]
def plus (p q : RP) : RP := p ++ q
def times (p q : RP) : RP :=
  p.flatMap (fun m => q.map fun n => (m.1*n.1,m.2 ++ n.2))
def opp (p : RP) : RP := times (lit (-1)) p
def minus (p q : RP) : RP := plus p (opp q)
def sqr (p : RP) : RP := times p p

def power (p : RP) : ℕ → RP
  | 0 => lit 1
  | k+1 => times (power p k) p

section

variable {R : Type} [CommRing R] (a : ℚ →+* R) (v : ℕ → R)

@[simp] theorem interp_nil : interp a v [] = 0 := rfl

@[simp] theorem interp_cons (r : ℚ × List ℕ) (p : RP) :
    interp a v (r::p) = a r.1 * (r.2.map v).prod + interp a v p := by simp [interp]

@[simp] theorem interp_lit (q : ℚ) : interp a v (lit q) = a q := by simp [lit]

@[simp] theorem interp_vr (i : ℕ) : interp a v (vr i) = v i := by simp [vr]

@[simp] theorem interp_plus (p q : RP) :
    interp a v (plus p q) = interp a v p + interp a v q := by simp [plus,interp]

theorem interp_times (p q : RP) : interp a v (times p q) = interp a v p * interp a v q := by
  induction p with
  | nil => simp [times]
  | cons r p ih =>
    have aux : interp a v (q.map fun n => (r.1*n.1,r.2++n.2)) =
        a r.1 * (r.2.map v).prod * interp a v q := by
      clear ih
      induction q with
      | nil => simp
      | cons u q h =>
        simp only [List.map_cons,interp_cons,h,map_mul,List.map_append,List.prod_append]
        ring
    rw [show times (r::p) q = plus (q.map fun n => (r.1*n.1,r.2++n.2)) (times p q) by
      simp [times,plus],interp_plus,aux,ih,interp_cons,add_mul]

@[simp] theorem interp_power (p : RP) (k : ℕ) : interp a v (power p k) = (interp a v p)^k := by
  induction k with
  | zero => simp [power]
  | succ k ih => rw [power,interp_times,ih,pow_succ]

theorem interp_comp {S : Type} [CommRing S] (f : R →+* S) (p : RP) :
    f (interp a v p) = interp (f.comp a) (f ∘ v) p := by
  simp [interp,map_list_sum,map_list_prod,List.map_map,Function.comp_def]

end

variable (v : Env) (p q : RP) (i : ℕ)

theorem special (x : ℝ) :
    (up i v p).eval x = ev (Function.update v i x) p := by
  have e : (evalRingHom x).comp (C.comp (algebraMap ℚ ℝ)) = algebraMap ℚ ℝ := by ext; simp
  have f : evalRingHom x ∘ inVar i v = Function.update v i x := by
    ext j
    by_cases h : j = i <;> simp [Function.update,inVar,h]
  change evalRingHom x (up i v p) = _
  rw [up,interp_comp,e,f]
  rfl

@[simp] theorem ev_lit (r : ℚ) : ev v (lit r) = (r:ℝ) := interp_lit _ _ _
@[simp] theorem ev_vr : ev v (vr i) = v i := interp_vr _ _ _
@[simp] theorem ev_plus : ev v (plus p q) = ev v p + ev v q := interp_plus _ _ _ _
@[simp] theorem ev_times : ev v (times p q) = ev v p * ev v q := interp_times _ _ _ _
@[simp] theorem ev_opp : ev v (opp p) = - ev v p := by simp [opp]
@[simp] theorem ev_minus : ev v (minus p q) = ev v p - ev v q := by simp [minus,sub_eq_add_neg]
@[simp] theorem ev_power (k : ℕ) : ev v (power p k) = ev v p ^ k := interp_power _ _ _ _

@[simp] theorem up_lit (r : ℚ) : up i v (lit r) = C (r:ℝ) := interp_lit _ _ _
@[simp] theorem up_vr : up i v (vr i) = X := (interp_vr _ _ _).trans (by simp [inVar])
@[simp] theorem up_plus : up i v (plus p q) = up i v p + up i v q := interp_plus _ _ _ _
@[simp] theorem up_times : up i v (times p q) = up i v p * up i v q := interp_times _ _ _ _
@[simp] theorem up_opp : up i v (opp p) = -up i v p := by simp [opp]
@[simp] theorem up_minus : up i v (minus p q) = up i v p - up i v q := by simp [minus,sub_eq_add_neg]
@[simp] theorem up_sqr : up i v (sqr p) = up i v p ^ 2 := by simp [sqr,sq]
@[simp] theorem up_power (k : ℕ) : up i v (power p k) = up i v p ^ k := interp_power _ _ _ _

section
variable {Z : Type} [Primcodable Z] {a : Z → ℚ} {j k : Z → ℕ} {u w : Z → RP}

@[fun_prop] theorem cLit (h : Computable a) : Computable fun z => lit (a z) := by unfold lit; fun_prop
@[fun_prop] theorem cVr (h : Computable j) : Computable fun z => vr (j z) := by unfold vr; fun_prop
@[fun_prop] theorem cPlus (h : Computable u) (e : Computable w) : Computable fun z => plus (u z) (w z) :=
  append h e

@[fun_prop] theorem cTimes (h : Computable u) (e : Computable w) :
    Computable fun z => times (u z) (w z) := by
  apply Eff.flatMap h (g := fun z m => (w z).map fun n => (m.1*n.1,m.2++n.2))
  apply Eff.map (e.comp fst) (g := fun (t : Z × ℚ × List ℕ) (n : ℚ × List ℕ) => (t.2.1*n.1,t.2.2++n.2))
  fun_prop

@[fun_prop] theorem cOpp (h : Computable u) : Computable fun z => opp (u z) := by unfold opp; fun_prop
@[fun_prop] theorem cMinus (h : Computable u) (e : Computable w) : Computable fun z => minus (u z) (w z) :=
  cPlus h (cOpp e)
@[fun_prop] theorem cSqr (h : Computable u) : Computable fun z => sqr (u z) := cTimes h h
@[fun_prop] theorem cPower (h : Computable u) (e : Computable k) :
    Computable fun z => power (u z) (k z) :=
  recur (a := fun z => power (u z)) (step := fun t => times t.2.2 (u t.1)) e
    (const _) (by fun_prop) (fun _ _ => rfl)

end

end SwitchingUES.Supplement.QE
