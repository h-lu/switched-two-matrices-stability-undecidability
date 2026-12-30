module

public import SwitchingSupplement.Proof.Clamp
public import SwitchingSupplement.Proof.Drift

/-! The distinguished tensor coordinate splits off exactly at zero scaling. The remaining dynamics are independent of the parameter. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Dynamics Pencils Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

variable (S : Detector p I J O) (e : Layout p I J O n)

omit [Fintype O] in
theorem key_warp : warp S 0 (pin (key S)) = 0 := by
  ext j
  by_cases h : j = key S <;> simp [warp,pin,h]

omit [Fintype O] in
theorem off_check (v : ℝ) (s : Point p) (o : Out p J O) :
    (body S 0 s).C v o (pin (key S)) = 0 := by
  change check S 0 o (warp _ _ _) = 0
  rw [key_warp]
  exact (rational S 0 o).at_zero

omit [Fintype O] in
theorem static (s : Point p) : body S 0 s = body S 0 0 := by
  have q : κ 0 s = κ 0 (0:Point p) := by ext; simp [κ]
  have a : move S 0 s = move S 0 0 := by funext v x; simp only [move,q]
  simp only [body,a]

theorem fixed_limit (s : Point p) : (pair S e 0 0).eval s = (pair S e 0 0).eval 0 := by
  rw [pair_eq,pair_eq]
  funext i
  change matrix e (damped (body S 0 s) 0) (ends i) = matrix e (damped (body S 0 0) 0) (ends i)
  rw [static S s]

theorem first_row (i : Fin 2) (l : Fin n) :
    (pair S e 0 0).eval 0 i (e (orig (key S))) l = 0 := by
  obtain ⟨j,rfl⟩ := e.surjective l
  rw [pair_eq,entry]
  change move S 0 0 _ _ (key S) - pull (body S 0 0) _ _ (key S) = 0
  simp only [move_key,pull,off_check,zero_mul,Finset.sum_const_zero,sub_zero]

theorem first_col (i : Fin 2) (l : Fin n) :
    (pair S e 0 0).eval 0 i l (e (orig (key S))) = 0 := by
  obtain ⟨j,rfl⟩ := e.surjective l
  rw [pair_eq,entry]
  have z : pin (orig (key S)) = (embed (pin (key S)) : Vec (All p I J O)) :=
    (extend_pin (key S)).symm
  have b : move S 0 0 (ends i) (pin (key S)) = 0 := by
    rw [← move_warp (c := 0),key_warp]
    ext l
    have u := ((column_pattern S 0).free l).basis 0 (ends i) 0
    simpa only [body,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using u
  rw [z,embed_action (off_check S (ends i) 0)]
  change embed (move S 0 0 (ends i) _) j = 0
  rw [b]
  cases j <;> rfl

theorem splits {K : Set (Point p)} (a : S.Exact K) :
    Positive.Splits (e (orig (key S))) ((pair S e 0 0).eval 0) := by
  let : NeZero n := ⟨(order e).ne'⟩
  have b := balanced S (ξ := 0) (by norm_num) (s := 0) ⟨le_rfl,fun _ => zero_le_one⟩
  exact ⟨first_row S e,first_col S e,Positive.clamp_tag b (rep S e 0 0 0)
    (fun _ hv _ h => detached a hv h)⟩

end SwitchingUES.Supplement.Column
