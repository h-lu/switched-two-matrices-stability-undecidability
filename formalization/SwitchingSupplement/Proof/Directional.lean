module

public import SwitchingSupplement.Proof.Strict

/-! The exact polynomial derivative along an arbitrary measurable hull trajectory. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open MvPolynomial
variable {m n d : ℕ} {x : ℝ → State n} {t : ℝ} {u : State n}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

def drift (V : Poly n) (x y : State n) : ℝ :=
  ∑ j, eval x (pderiv j V) * y j

theorem continuous_eval (V : Poly n) : Continuous (fun x : State n => eval x V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (continuous_apply i)

theorem continuous_drift (V : Poly n) (M : Mat n ℝ) :
    Continuous (fun x => drift V x (M.mulVec x)) :=
  continuous_finsetSum _ fun j _ =>
    (continuous_eval _).mul ((continuous_apply j).comp
      (continuous_const.matrix_mulVec continuous_id))

theorem ac_eval (V : Poly n) (h : AbsolutelyContinuousOnInterval x 0 t) :
    AbsolutelyContinuousOnInterval (fun r => eval (x r) V) 0 t := by
  induction V using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact const_ac _ _ _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (index_ac h i)

theorem derivative (V : Poly n) (h : HasDerivAt x u t) :
    HasDerivAt (fun r => eval (x r) V) (drift V (x t) u) t := by
  induction V using MvPolynomial.induction_on with
  | C a => simpa [drift] using (hasDerivAt_const t a)
  | add p q hp hq =>
    simp only [map_add,drift,add_mul,Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    convert hp.fun_mul (index_derivative h i) using 1
    simp only [drift,pderiv_mul,map_add,map_mul,eval_X,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ he; simp [pderiv_X_of_ne he.symm]
    simp

theorem linear (V : Poly n) (x y z : State n) (a b : ℝ) :
    drift V x (a • y + b • z) = a * drift V x y + b * drift V x z := by
  simp only [drift,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem onHull (V : Poly n) (A : Family m n) (x : State n) {r : ℝ}
    (h : ∀ i, drift V x ((A i).mulVec x) ≤ r) {M : Mat n ℝ}
    (hm : M ∈ convexHull ℝ (range A)) : drift V x (M.mulVec x) ≤ r := by
  let S := {Y : Mat n ℝ | drift V x (Y.mulVec x) ≤ r}
  have c : Convex ℝ S := by
    intro X hx Y hy a b ha hb e
    change drift _ _ _ ≤ _
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,linear]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
      (by rw [← add_mul,e,one_mul])
  exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) c hm

theorem excludes_contact [NeZero n] {A : Family 2 n} {g : Quad n} (h : Certificate A d) :
    ¬g.Contact A := by
  obtain ⟨_,V,_,_,hv⟩ := h
  rintro ⟨B,hb,x,hx,h1⟩
  have max (i : Fin 2) := (Strict.compact_unit g).exists_isMaxOn (Strict.nonempty_unit g)
    (continuous_drift V (A i)).continuousOn
  choose y hy hm using max
  let b := fun i => drift V (y i) ((A i).mulVec (y i))
  have hn (i : Fin 2) : b i < 0 := (hv _ fun e => by
    have he : g.len (y i) = 1 := hy i
    simp [e] at he).2 i
  let r := Max.max (b 0) (b 1)
  have hr : r < 0 := max_lt (hn 0) (hn 1)
  have hu : ∀ᵐ s ∂time, deriv (fun t => eval (x t) V) s ≤ r := by
    filter_upwards [hb.2,hx.2,ae_time_pos] with s hs hd hp
    rw [(derivative V hd).deriv]
    refine onHull _ _ _ (fun i => (hm i (show g.len (x s) = 1 from h1 _ hp.le)).trans ?_) hs
    change b i ≤ r
    fin_cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  let T := (eval (x 0) V + 1) / (-r)
  have hv0 (s : ℝ) (hs : 0 ≤ s) : 0 < eval (x s) V :=
    (hv _ fun e => by have a := h1 _ hs; simp [e] at a).1
  have hT : 0 < T := div_pos (by linarith [hv0 0 le_rfl]) (neg_pos.mpr hr)
  have a := ac_eval V (hx.1 _ hT.le)
  have cmp : eval (x T) V - eval (x 0) V ≤ ∫ _s in (0:ℝ)..T, r := by
    rw [← a.integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict hT.le a.intervalIntegrable_deriv
      intervalIntegrable_const
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      ((ae_time.mp hu).mono fun _ h hs => h hs.1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at cmp
  have e : T * -r = eval (x 0) V + 1 := div_mul_cancel₀ _ (neg_pos.mpr hr).ne'
  linarith [hv0 T hT.le]

end SwitchingUES.Supplement.PolyLyap
