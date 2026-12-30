module

public import SwitchingSupplement.Proof.Powers

/-! Stable lists admit the required homogeneous polynomial, with the exact positive total degree. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open MvPolynomial

variable {n m : ℕ}

def form (u : State n) : Poly n := ∑ i, C (u i) * X i

def candidate (F : Finset (State n)) (k : ℕ) := ∑ u ∈ F, (form u)^(2*k+2)

theorem form_homogeneous (u : State n) : IsHomogeneous (form u) 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

theorem candidate_homogeneous (F : Finset (State n)) (k : ℕ) :
    IsHomogeneous (candidate F k) (2*k+2) :=
  IsHomogeneous.sum _ _ _ fun i _ => by simpa only [one_mul] using (form_homogeneous i).pow (2*k+2)

theorem eval_form (u x : State n) : eval x (form u) = u ⬝ᵥ x := by simp [form,dotProduct]

theorem eval_candidate (F : Finset (State n)) (k : ℕ) (x : State n) :
    eval x (candidate F k) = ∑ u ∈ F, (u ⬝ᵥ x)^(2*k+2) := by
  simp only [candidate,map_sum,map_pow,eval_form]

theorem positive {F : Finset (State n)} {x : State n} (k : ℕ)
    (h : ∃ u ∈ F, u ⬝ᵥ x ≠ 0) : 0 < eval x (candidate F k) := by
  rw [eval_candidate,show 2*k+2 = 2*(k+1) by omega]
  obtain ⟨u,hu,he⟩ := h
  exact Finset.sum_pos' (fun v _ => by rw [← even_abs]; positivity)
    ⟨u,hu,by rw [← even_abs]; positivity⟩

theorem drift_eval (F : Finset (State n)) (k : ℕ) (x : State n) (M : Mat n ℝ) :
    drift (candidate F k) x (M.mulVec x) =
      (↑(2*k+2:ℕ) : ℝ) * (∑ u ∈ F, (u ⬝ᵥ x)^(2*k) * changeRate u x M) := by
  let y := fun t => (Single.expAt M t).mulVec x
  have d : HasDerivAt y (M.mulVec x) 0 := by
    simpa only [Single.expAt_zero,mul_one,y] using mv_derivative x (Single.d_expAt M 0)
  have e : y 0 = x := by simp [y]
  have h := derivative (candidate F k) d
  simp only [eval_candidate,e] at h
  apply h.unique
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun u t => (u ⬝ᵥ y t)^(2*k+2))
  intro u _
  convert (Rank.d_dot u d).fun_pow (2*k+2) using 1
  rw [e,show 2*k+2-1 = 2*k+1 by omega,pow_succ]
  unfold changeRate
  ring

theorem exists_certificate [NeZero n] [NeZero m] {A : Family m n} (h : UES A) :
    ∃ d, Certificate A d := by
  obtain ⟨k,F,hF⟩ := support h
  have hom := candidate_homogeneous F k
  have nonzero : candidate F k ≠ 0 := by
    intro hz
    have e := positive k (hF 1 one_ne_zero).1
    rw [hz,map_zero] at e
    exact lt_irrefl _ e
  refine ⟨2*k+2,by omega,_,hom,hom.totalDegree nonzero,?_⟩
  intro x hx
  refine ⟨positive k (hF x hx).1,?_⟩
  intro i
  change drift (candidate F k) x ((A i).mulVec x) < 0
  rw [drift_eval]
  exact mul_neg_of_pos_of_neg (by positivity) ((hF x hx).2 i)

end SwitchingUES.Supplement.PolyLyap
