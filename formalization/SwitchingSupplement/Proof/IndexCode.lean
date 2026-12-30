module

public import SwitchingSupplement.Proof.Charts

/-! Finite sign programs for both tails and the complete doubled Cauchy index. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial FeedbackProof FeedbackProof.Eff Computable

def tailSign (b : Bool) (p : UP) := if b then low p else high p
def tailCode (i : ℕ) (b : Bool) (f : RP) : ℕ → Chart
  | 0 => fixed 0
  | d+1 => fork (coeff i d f) (tailCode i b f d)
    (mulC (signChart (coeff i d f)) (fixed (if b then (-1)^d else 1)))

def tailFull (i : ℕ) (b : Bool) (f : RP) := tailCode i b f (mass f + 1)

def border (i : ℕ) (f g : RP) :=
  subC (mulC (tailFull i false f) (tailFull i false g))
    (mulC (tailFull i true f) (tailFull i true g))

abbrev Job := ℕ × RP × RP
def smaller (x : ℕ × Job) := x.2
def swap (x : ℕ × Job) : Job :=
  (x.2.1, remainder x.2.1 x.1 x.2.2.1 x.2.2.2, x.2.2.1)
def join (x : (ℕ × Job) × Chart × Chart) :=
  let i := x.1.2.1
  let d := x.1.1
  let f := x.1.2.2.1
  let r := (swap x.1).2.1
  fork (coeff i d f) x.2.1 (subC (border i f r) x.2.2)

def run : ℕ → Job → Chart
  | 0, _ => fixed 0
  | d+1, x => join ((d,x),run d (smaller (d,x)),run d (swap (d,x)))

def result (i : ℕ) (f g : RP) := run (mass f + 1) (i,f,g)

variable {i d : ℕ} {v : Env} {f : RP}

theorem tailCode_spec (b : Bool) (h : Below (up i v f) d) :
    Shows v (tailCode i b f d) (tailSign b (up i v f)) := by
  induction d with
  | zero =>
    rw [tailCode,h.zero]
    have e : tailSign b 0 = 0 := by simp [tailSign,high,low]
    rw [e]; exact shows_fixed
  | succ d ih =>
    rw [tailCode]
    apply shows_fork
    · intro e
      rw [(coeff_spec _ _ _ _).2] at e
      exact ih (h.down e)
    intro e
    rw [(coeff_spec _ _ _ _).2] at e
    have eq : tailSign b (up i v f) =
        sign v (coeff i d f) * (if b then (-1)^d else 1) := by
      unfold tailSign low high sign
      rw [leadingCoeff,h.exact e,(coeff_spec _ _ _ _).2]
      split <;> simp
    rw [eq]
    exact shows_sign.mul shows_fixed

theorem tailFull_spec (i : ℕ) (v : Env) (b : Bool) (f : RP) :
    Shows v (tailFull i b f) (tailSign b (up i v f)) :=
  tailCode_spec b (estimate i v f)

theorem border_spec (i : ℕ) (v : Env) (f g : RP) :
    Shows v (border i f g) (high (up i v f) * high (up i v g) - low (up i v f) * low (up i v g)) :=
  ((tailFull_spec i v false f).mul (tailFull_spec i v false g)).sub
    ((tailFull_spec i v true f).mul (tailFull_spec i v true g))

theorem run_spec (h : Below (up i v f) d) (g : RP) :
    Shows v (run d (i,f,g)) (index (up i v f) (up i v g)) := by
  induction d generalizing f g with
  | zero =>
    rw [run,h.zero,index_left_zero]
    exact shows_fixed
  | succ d ih =>
    rw [run]
    change Shows v (fork (coeff i d f) (run d (i,f,g))
      (subC (border i f (remainder i d f g)) (run d (i,remainder i d f g,f)))) _
    apply shows_fork
    · intro e
      rw [(coeff_spec _ _ _ _).2] at e
      exact ih (h.down e) g
    intro e
    rw [(coeff_spec _ _ _ _).2] at e
    obtain ⟨b,m⟩ := remainder_spec h e g
    have t := (border_spec i v f (remainder i d f g)).sub (ih b f)
    rw [← reciprocity,add_sub_cancel_right,m] at t
    exact t

theorem result_spec (i : ℕ) (v : Env) (f g : RP) :
    Shows v (result i f g) (index (up i v f) (up i v g)) := run_spec (estimate i v f) _

section
variable {Z : Type} [Primcodable Z] {j a : Z → ℕ} {b : Z → Bool} {u w : Z → RP}

@[fun_prop] theorem cTailCode (hj : Computable j) (hb : Computable b) (hu : Computable u)
    (ha : Computable a) : Computable fun z => tailCode (j z) (b z) (u z) (a z) := by
  apply recur (a := fun z => tailCode (j z) (b z) (u z))
    (step := fun t => fork (coeff (j t.1) t.2.1 (u t.1)) t.2.2
      (mulC (signChart (coeff (j t.1) t.2.1 (u t.1)))
        (fixed (if b t.1 then (-1)^t.2.1 else 1)))) ha (const (fixed 0)) _ (fun _ _ => rfl)
  fun_prop

@[fun_prop] theorem cTailFull (hj : Computable j) (hb : Computable b) (hu : Computable u) :
    Computable fun z => tailFull (j z) (b z) (u z) := by unfold tailFull; fun_prop

@[fun_prop] theorem cBorder (hj : Computable j) (hu : Computable u) (hw : Computable w) :
    Computable fun z => border (j z) (u z) (w z) := by unfold border; fun_prop

theorem cRun : Computable fun t : ℕ × Job => run t.1 t.2 := by
  have cs : Computable swap := by unfold swap; fun_prop
  apply Programs.binary (f := run) (fun _ => fixed 0) smaller swap join (const _) snd cs
  · unfold join; fun_prop
  · exact fun _ => rfl
  · exact fun _ _ => rfl

@[fun_prop] theorem cResult (hj : Computable j) (hu : Computable u) (hw : Computable w) :
    Computable fun z => result (j z) (u z) (w z) :=
  cRun.comp ((natAdd (cMass hu) (const 1)).pair (hj.pair (hu.pair hw)))
end

end SwitchingUES.Supplement.QE
