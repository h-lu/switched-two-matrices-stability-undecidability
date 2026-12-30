module

public import SwitchingSupplement.Proof.Formula

/-! Uniform quantifier elimination for rational polynomial sign formulas. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open FeedbackProof FeedbackProof.Eff Computable

def selectC (b : ℚ → Bool) (l : Chart) : Formula := l.flatMap fun t => if b t.1 then [t.2] else []
def ask (i : ℕ) (b : Bool) (t : Bool × RP) : Formula :=
  selectC (fun q => decide (q = if t.1 then 0 else 1)) (tailFull i b t.2)

def askAll (i : ℕ) (b : Bool) (c : Clause RP) := conjunction (c.map (ask i b))
def atRoots (i : ℕ) (f : RP) (c : Clause RP) :=
  selectC (fun q => decide (0 < q)) (countCode i f c (lit 1))

def equation (c : Clause RP) : RP := c.foldr (fun t f =>
  plus (if t.1 then sqr t.2 else lit 0) f) (lit 0)
def strict (c : Clause RP) : RP := c.foldr (fun t f =>
  times (if t.1 then lit 1 else t.2) f) (lit 1)

def solveClause (i : ℕ) (c : Clause RP) : Formula :=
  either (askAll i false c) (either (askAll i true c)
    (either (atRoots i (equation c) c) (atRoots i (dx i (strict c)) c)))

def ex (i : ℕ) (d : Formula) := disjunction (d.map (solveClause i))
theorem select_spec {v : Env} {l : Chart} {q : ℚ} (h : Shows v l q) (b : ℚ → Bool) :
    Truth v (selectC b l) ↔ b q = true := by
  constructor
  · rintro ⟨c,hc,e⟩
    obtain ⟨⟨r,a⟩,ha,u⟩ := List.mem_flatMap.mp hc
    change c ∈ (if b r then [a] else []) at u
    split at u
    next m =>
      obtain rfl := List.mem_singleton.mp u
      rw [← (h r).mp ⟨_,ha,e⟩]
      exact m
    simp at u
  intro g
  obtain ⟨a,ha,u⟩ := (h q).mpr rfl
  exact ⟨a,List.mem_flatMap.mpr ⟨(q,a),ha,by simp [g]⟩,u⟩

theorem ask_spec (i : ℕ) (v : Env) (b : Bool) (c : Clause RP) :
    Truth v (askAll i b c) ↔ Holds (tailSign b) (liftClause i v c) := by
  rw [askAll,true_all]
  have eq (t : Bool × RP) : Truth v (ask i b t) ↔
      tailSign b (up i v t.2) = (if t.1 then 0 else 1) := by
    rw [ask,select_spec (tailFull_spec _ _ _ _),decide_eq_true_eq]
  simp only [eq,Holds,liftClause,List.forall_mem_map]

theorem atRoots_spec (i : ℕ) (v : Env) (f : RP) (c : Clause RP) :
    Truth v (atRoots i f c) ↔ ∃ x ∈ roots (up i v f), Holds (value x) (liftClause i v c) := by
  rw [atRoots,select_spec (count_spec _ _ _ _ _),decide_eq_true_eq,weight_pos]

theorem up_equation (i : ℕ) (v : Env) (c : Clause RP) :
    up i v (equation c) = eqs (liftClause i v c) := by
  induction c with
  | nil => simp [equation,eqs,liftClause]
  | cons t c ih =>
    rw [show equation (t::c) = plus (if t.1 then sqr t.2 else lit 0) (equation c) from rfl,
      up_plus,ih]
    obtain ⟨_|_,p⟩ := t <;> simp [eqs,liftClause]

theorem up_strict (i : ℕ) (v : Env) (c : Clause RP) :
    up i v (strict c) = pos (liftClause i v c) := by
  induction c with
  | nil => simp [strict,pos,liftClause]
  | cons t c ih =>
    rw [show strict (t::c) = times (if t.1 then lit 1 else t.2) (strict c) from rfl,
      up_times,ih]
    obtain ⟨_|_,p⟩ := t <;> simp [pos,liftClause]

theorem solveClause_spec (i : ℕ) (v : Env) (c : Clause RP) :
    Truth v (solveClause i c) ↔ ∃ x, Holds (sign (Function.update v i x)) c := by
  have eq (x : ℝ) : Holds (sign (Function.update v i x)) c ↔ Holds (value x) (liftClause i v c) := by
    simp only [Holds,liftClause,List.forall_mem_map,sign,value,special]
  simp only [solveClause,true_either,ask_spec,atRoots_spec,up_dx,up_equation,up_strict,eq]
  exact (test _).symm

@[simp] theorem ex_spec {i : ℕ} {v : Env} {d : Formula} :
    Truth v (ex i d) ↔ ∃ x, Truth (Function.update v i x) d := by
  rw [ex,true_some]
  simp only [solveClause_spec]
  constructor
  · rintro ⟨c,hc,x,h⟩; exact ⟨x,c,hc,h⟩
  rintro ⟨x,c,hc,h⟩; exact ⟨c,hc,x,h⟩

section
variable {Z : Type} [Primcodable Z] {j : Z → ℕ} {a : Z → Bool}
    {u : Z → RP} {l : Z → Chart} {c : Z → Clause RP} {d : Z → Formula}

theorem cSelectC {b : Z → ℚ → Bool} (hl : Computable l)
    (h : Computable fun z : Z × ℚ => b z.1 z.2) :
    Computable fun z => selectC (b z) (l z) := by
  apply Eff.flatMap hl (g := fun z t => if b z t.1 then [t.2] else [])
  have hb : Computable fun z : Z × ℚ × Clause RP => b z.1 z.2.1 :=
    h.comp (fst.pair (fst.comp snd))
  exact Eff.choose (Eff.of_bool hb) (by fun_prop) (const [])

@[fun_prop] theorem cAsk {t : Z → Bool × RP} (hj : Computable j) (ha : Computable a)
    (ht : Computable t) : Computable fun z => ask (j z) (a z) (t z) := by
  apply cSelectC (b := fun z q => decide (q = if (t z).1 then 0 else 1))
  · fun_prop
  fun_prop

@[fun_prop] theorem cAskAll (hj : Computable j) (ha : Computable a) (hc : Computable c) :
    Computable fun z => askAll (j z) (a z) (c z) := by
  apply cConjunction
  apply Eff.map hc (g := fun z => ask (j z) (a z))
  fun_prop

@[fun_prop] theorem cAtRoots (hj : Computable j) (hu : Computable u) (hc : Computable c) :
    Computable fun z => atRoots (j z) (u z) (c z) := by
  apply cSelectC (b := fun _ q => decide (0 < q))
  · fun_prop
  fun_prop

@[fun_prop] theorem cEquation (hc : Computable c) :
    Computable fun z => equation (c z) := by
  apply Eff.foldr hc (const (lit 0)) (g := fun _ t f => plus (if t.1 then sqr t.2 else lit 0) f)
  fun_prop

@[fun_prop] theorem cStrict (hc : Computable c) :
    Computable fun z => strict (c z) := by
  apply Eff.foldr hc (const (lit 1)) (g := fun _ t f => times (if t.1 then lit 1 else t.2) f)
  fun_prop

@[fun_prop] theorem cEx (hj : Computable j) (hd : Computable d) :
    Computable fun z => ex (j z) (d z) := by
  apply cDisjunction
  apply Eff.map hd (g := fun z => solveClause (j z))
  unfold solveClause
  fun_prop

end

end SwitchingUES.Supplement.QE
