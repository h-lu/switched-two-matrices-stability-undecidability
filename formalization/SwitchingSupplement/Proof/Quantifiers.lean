module

public import SwitchingSupplement.Proof.Eliminate

/-! Blocks of real quantifiers and finite sums in the encoded arithmetic language. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open FeedbackProof FeedbackProof.Eff Computable

def SameOff (l : List ℕ) (v w : Env) := ∀ j, j ∉ l → w j = v j

def someBlock (l : List ℕ) (d : Formula) := l.foldr ex d
def allBlock (l : List ℕ) (d : Formula) := negate (someBlock l (negate d))

theorem some_spec (l : List ℕ) (d : Formula) (v : Env) :
    Truth v (someBlock l d) ↔ ∃ w, SameOff l v w ∧ Truth w d := by
  induction l generalizing v with
  | nil =>
    constructor
    · intro h; exact ⟨v,fun _ _ => rfl,h⟩
    rintro ⟨w,a,h⟩
    obtain rfl : v = w := (funext fun j => a j (by simp)).symm
    exact h
  | cons i l ih =>
    rw [show someBlock (i::l) d = ex i (someBlock l d) from rfl,ex_spec]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨w,b,q⟩ := (ih _).mp h
      refine ⟨w,?_,q⟩
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [b _ hj.2,Function.update_of_ne hj.1]
    rintro ⟨w,b,q⟩
    refine ⟨w i,(ih _).mpr ⟨w,?_,q⟩⟩
    intro j hj
    by_cases he : j = i
    · simp [he]
    rw [Function.update_of_ne he]
    exact b j (by simp [he,hj])

theorem all_spec (l : List ℕ) (d : Formula) (v : Env) :
    Truth v (allBlock l d) ↔ ∀ w, SameOff l v w → Truth w d := by
  simp [allBlock,some_spec]

def total (l : List RP) : RP := l.flatten
def prod (l : List RP) := l.foldr times (lit 1)

theorem total_eq (l : List RP) (v : Env) : ev v (total l) = (l.map (ev v)).sum := by
  induction l with
  | nil => simp [total]
  | cons p l ih => rw [show total (p::l) = p ++ total l from rfl,ev_append,ih,List.map_cons,List.sum_cons]

theorem prod_eq (l : List RP) (v : Env) : ev v (prod l) = (l.map (ev v)).prod := by
  induction l with
  | nil => simp [prod]
  | cons p l ih => rw [show prod (p::l) = times p (prod l) from rfl,ev_times,ih,List.map_cons,List.prod_cons]

def sigma {n : ℕ} (f : Fin n → RP) := total (List.ofFn f)

@[simp] theorem eval_sigma {n : ℕ} (f : Fin n → RP) (v : Env) :
    ev v (sigma f) = ∑ j, ev v (f j) := by
  rw [sigma,total_eq,List.map_ofFn,List.sum_ofFn]
  rfl

section
variable {Z : Type} [Primcodable Z] {u : Z → List ℕ} {d : Z → Formula} {l : Z → List RP}

@[fun_prop] theorem cSomeBlock (h : Computable u) (c : Computable d) :
    Computable fun z => someBlock (u z) (d z) := by
  apply Eff.foldr h c (g := fun _ => ex)
  fun_prop

@[fun_prop] theorem cAllBlock (h : Computable u) (c : Computable d) :
    Computable fun z => allBlock (u z) (d z) := by unfold allBlock; fun_prop

@[fun_prop] theorem cTotal (c : Computable l) : Computable fun z => total (l z) := flatten c
@[fun_prop] theorem cProd (c : Computable l) : Computable fun z => prod (l z) := by
  apply Eff.foldr c (const (lit 1)) (g := fun _ => times)
  fun_prop

theorem cSigma {n : ℕ} {f : Z → Fin n → RP} (c : ∀ i, Computable fun z => f z i) :
    Computable fun z => sigma (f z) :=
  cTotal (list_ofFn (f := fun i z => f z i) c)

end

end SwitchingUES.Supplement.QE
