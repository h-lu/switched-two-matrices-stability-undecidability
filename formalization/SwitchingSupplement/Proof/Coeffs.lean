module

public import SwitchingSupplement.Proof.RationalSyntax

/-! Effective differentiation, extraction of coefficients and a syntactic degree bound. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial FeedbackProof FeedbackProof.Eff Computable

def splitStep (i j : ℕ) (t : ℕ × RP) :=
  if i = j then (t.1+1,t.2) else (t.1,times (vr j) t.2)

def splitWord (i : ℕ) (t : ℚ × List ℕ) := t.2.foldr (splitStep i) (0,lit t.1)

def coeff (i k : ℕ) (p : RP) := p.flatMap fun t =>
  if k = (splitWord i t).1 then (splitWord i t).2 else []

def monD (i : ℕ) (t : ℚ × List ℕ) : RP :=
  let u := splitWord i t
  times (times u.2 (lit u.1)) (power (vr i) (u.1-1))

def dx (i : ℕ) (p : RP) := p.flatMap (monD i)
def mass (p : RP) := p.foldr (fun t n => t.2.length + n) 0

variable (i k : ℕ) (v : Env) (p : RP)

@[simp] theorem up_nil : up i v [] = 0 := rfl
@[simp] theorem ev_nil : ev v [] = 0 := rfl
@[simp] theorem up_append (q : RP) : up i v (p++q) = up i v p + up i v q := up_plus _ _ _ _
@[simp] theorem ev_append (q : RP) : ev v (p++q) = ev v p + ev v q := ev_plus _ _ _

theorem split_spec (t : ℚ × List ℕ) :
    let u := splitWord i t
    u.1 ≤ t.2.length ∧ up i v u.2 = C (ev v u.2) ∧
      up i v [t] = C (ev v u.2) * X^u.1 := by
  obtain ⟨a,l⟩ := t
  induction l with
  | nil => simp [splitWord,← show lit a = [(a,[])] by rfl]
  | cons j l ih =>
    let u := splitWord i (a,l)
    have e : up i v [(a,j::l)] = inVar i v j * up i v [(a,l)] := by
      simp only [up,interp_cons,List.map_cons,List.prod_cons,interp_nil,add_zero]
      ring
    dsimp only at ih ⊢
    obtain ⟨le,ha,hb⟩ := ih
    rw [show splitWord i (a,j::l) = splitStep i j u from rfl,List.length_cons,e,hb]
    change (splitStep i j u).1 ≤ _ ∧ _ ∧ inVar i v j * (C (ev v u.2) * X^u.1) = _
    by_cases hij : i = j
    · subst j
      simp only [splitStep,ite_true,inVar,ha,u,pow_succ]
      exact ⟨Nat.succ_le_succ le,trivial,by ring⟩
    have ej : up i v (vr j) = C (v j) := (interp_vr _ _ _).trans (by simp [inVar,Ne.symm hij])
    simp only [splitStep,hij,ite_false,up_times,ev_times,ev_vr,ej,map_mul,inVar,Ne.symm hij]
    exact ⟨le.trans (Nat.le_succ _),by rw [show up i v u.2 = _ from ha],by ring⟩

theorem up_cons (t : ℚ × List ℕ) :
    up i v (t::p) = C (ev v (splitWord i t).2) * X^(splitWord i t).1 + up i v p := by
  rw [← (split_spec i v t).2.2]
  exact up_append i v [t] p

theorem coeff_spec :
    up i v (coeff i k p) = C (ev v (coeff i k p)) ∧
    ev v (coeff i k p) = (up i v p).coeff k := by
  induction p with
  | nil => simp [coeff]
  | cons t p ih =>
    rw [show coeff i k (t::p) = (if k = (splitWord i t).1 then (splitWord i t).2 else [])
        ++ coeff i k p from rfl,up_cons,coeff_add,coeff_C_mul_X_pow]
    split <;> simp only [up_append,ev_append,up_nil,ev_nil,ih.1,ih.2,map_add,map_zero,
      (split_spec i v t).2.1] <;> simp

theorem const_coeff : up i v (coeff i k p) = C ((up i v p).coeff k) := by
  rw [(coeff_spec i k v p).1,(coeff_spec i k v p).2]

theorem up_dx : up i v (dx i p) = (up i v p).derivative := by
  induction p with
  | nil => simp [dx]
  | cons t p ih =>
    rw [show dx i (t::p) = monD i t ++ dx i p from rfl,up_append,ih,up_cons,
      derivative_add,derivative_C_mul,derivative_pow,derivative_X]
    simp only [monD,up_times,up_lit,up_power,up_vr,(split_spec i v t).2.1,Rat.cast_natCast]
    ring

theorem degree_bound : (up i v p).natDegree ≤ mass p := by
  induction p with
  | nil => simp [mass]
  | cons t p ih =>
    rw [up_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ (ih.trans (Nat.le_add_left _ _)))
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans
      ((split_spec i v t).1.trans (Nat.le_add_right _ _)))

section
variable {Z : Type} [Primcodable Z] {j a : Z → ℕ} {u : Z → RP} {t : Z → ℚ × List ℕ}

@[fun_prop] theorem cSplitWord (h : Computable j) (e : Computable t) :
    Computable fun z => splitWord (j z) (t z) := by
  apply Eff.foldr (snd.comp e) ((const 0).pair (cLit (fst.comp e))) (g := fun z => splitStep (j z))
  unfold splitStep
  fun_prop

@[fun_prop] theorem cCoeff (h : Computable j) (ha : Computable a) (e : Computable u) :
    Computable fun z => coeff (j z) (a z) (u z) := by
  apply Eff.flatMap e (g := fun z t =>
    if a z = (splitWord (j z) t).1 then (splitWord (j z) t).2 else [])
  fun_prop

@[fun_prop] theorem cDx (h : Computable j) (e : Computable u) :
    Computable fun z => dx (j z) (u z) := by
  apply Eff.flatMap e (g := fun z => monD (j z))
  unfold monD
  fun_prop

@[fun_prop] theorem cMass (e : Computable u) : Computable fun z => mass (u z) := by
  apply Eff.foldr e (const 0) (g := fun _ t n => t.2.length + n)
  fun_prop

end

end SwitchingUES.Supplement.QE
