module

public import SwitchingSupplement.Proof.Words
public import SwitchingSupplement.Proof.Quantifiers

/-! Encoding the polynomial and all its actual partial derivatives, with separate state variables. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open QE MvPolynomial FeedbackProof FeedbackProof.Eff Computable
variable {n : ℕ}

def slot (w : Word n) := n + Encodable.encode w
def coeffs (n : ℕ) (v : Env) (w : Word n) := v (slot w)
def state (n : ℕ) (v : Env) : State n := fun j => v j

def template (n d : ℕ) : RP :=
  total ((words n d).map fun w => times (vr (slot w)) (QE.prod (w.map fun i : Fin n => vr i.val)))

theorem template_eval (n d : ℕ) (v : Env) :
    ev v (template n d) = eval (state n v) (poly d (coeffs n v)) := by
  rw [template,total_eq,poly,List.sum_toFinset _ (nodup_words _ _),map_list_sum]
  simp only [List.map_map,Function.comp_def,ev_times,ev_vr,QE.prod_eq,map_mul,
    eval_C,coeffs,product,map_list_prod,eval_X,state]

theorem derivative_update (V : Poly n) (x : State n) (i : Fin n) :
    HasDerivAt (fun t => eval (Function.update x i t) V) (eval x (pderiv i V)) (x i) := by
  have h : HasDerivAt (fun t => Function.update x i t) (Pi.single i 1 : State n) (x i) := by
    have eq : (fun t => Function.update x i t) = (fun t => x + (t - x i) • (Pi.single i 1 : State n)) := by
      ext t j
      by_cases e : j = i
      · subst j; simp
      simp [Function.update_of_ne e,Pi.single_eq_of_ne e]
    rw [eq]
    simpa only [one_smul] using
      ((((hasDerivAt_id' (x i)).sub_const (x i)).smul_const (Pi.single i 1 : State n)).const_add x)
  have h' := derivative V h
  simpa [drift,Pi.single_apply] using h'

theorem state_update (v : Env) (i : Fin n) (t : ℝ) :
    state n (Function.update v i.val t) = Function.update (state n v) i t := by
  ext j
  by_cases h : j = i
  · subst j; simp [state]
  simp [state,Function.update_of_ne h,Function.update_of_ne (show j.val ≠ i.val from
    fun e => h (Fin.ext e))]

theorem coeffs_update (v : Env) (i : Fin n) (t : ℝ) :
    coeffs n (Function.update v i.val t) = coeffs n v := by
  funext w
  exact Function.update_of_ne (show slot w ≠ i.val from
    ((i.isLt).trans_le (Nat.le_add_right n (Encodable.encode w))).ne') _ _

theorem eval_dx (d : ℕ) (v : Env) (i : Fin n) :
    ev v (dx i.val (template n d)) = eval (state n v) (pderiv i (poly d (coeffs n v))) := by
  let p := template n d
  have h := (up i.val v p).hasDerivAt (v i.val)
  rw [← up_dx,special,Function.update_eq_self] at h
  have e (t : ℝ) : (up i.val v p).eval t =
      eval (Function.update (state n v) i t) (poly d (coeffs n v)) := by
    rw [special,template_eval,state_update v i,coeffs_update v i]
  simp only [e] at h
  exact h.unique (derivative_update _ _ _)

def formCode (x : Fin n → ℚ) : RP :=
  sigma (fun j => times (lit (x j)) (vr j))

def driftCode (M : Mat n ℚ) (p : RP) : RP :=
  sigma (fun j => times (dx j p) (formCode (M j)))

theorem drift_spec (M : Mat n ℚ) (d : ℕ) (v : Env) :
    ev v (driftCode M (template n d)) =
      drift (poly d (coeffs n v)) (state n v)
        ((M.map fun q => (q:ℝ)).mulVec (state n v)) := by
  simp only [driftCode,eval_sigma,ev_times,eval_dx,formCode,ev_lit,ev_vr]
  rfl

variable {Z : Type} [Primcodable Z]

@[fun_prop] theorem cSlot {w : Z → Word n} (h : Computable w) :
    Computable fun z => slot (w z) := natAdd (const _) (Computable.encode.comp h)

@[fun_prop] theorem cTemplate (n : ℕ) {d : Z → ℕ} (h : Computable d) :
    Computable fun z => template n (d z) := by
  apply cTotal
  apply Eff.map (cWords n h) (g := fun _ w => times (vr (slot w)) (QE.prod (w.map fun i : Fin n => vr i.val)))
  apply cTimes (cVr (cSlot snd))
  apply cProd
  exact Eff.map snd (g := fun (_ : Z × Word n) (i : Fin n) => vr i.val)
    (cVr (Primrec.fin_val.to_comp.comp snd))

theorem cDriftCode {M : Z → Mat n ℚ} (h : ∀ i j, Computable fun z => M z i j)
    {p : Z → RP} (hp : Computable p) : Computable fun z => driftCode (M z) (p z) := by
  apply cSigma (f := fun z j => times (dx j (p z)) (formCode (M z j)))
  intro j
  apply cTimes (cDx (const _) hp)
  exact cSigma (f := fun z k => times (lit (M z j k)) (vr k))
    fun k => cTimes (cLit (h j k)) (const (vr k))

end SwitchingUES.Supplement.PolyLyap
