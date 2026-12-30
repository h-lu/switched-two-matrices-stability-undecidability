module

public import SwitchingSupplement.Proof.Records

/-! Explicit perturbation bounds for the two finite growth certificates. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Regions


variable {m n p R L N k : ℕ} {A : Table p m n ℚ}

structure Control (A : Table p m n ℚ) (R L : ℕ) : Prop where
  radius : ∀ s ∈ cube p, ∀ i, ‖atPoint A s i‖ ≤ (R : ℝ)
  slope : ∀ (s t : Point p) {a : ℝ}, 0 ≤ a → (∀ i, |s i - t i| ≤ a) →
    ∀ j, ‖atPoint A s j - atPoint A t j‖ ≤ (L:ℝ)*a

theorem control (A : Table p m n ℚ) : ∃ R L : ℕ, Control A R L := by
  let c := fun j => ∑ i, ∑ k, ∑ l, |((A j i k).slope l:ℝ)|
  obtain ⟨L,hL⟩ := exists_nat_gt (∑ j, c j)
  have bound (s t : Point p) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |s i - t i| ≤ a) (j) :
      ‖atPoint A s j - atPoint A t j‖ ≤ (L:ℝ)*a := by
    refine (norm_le_size _).trans (le_trans (b := c j * a) ?_ ?_)
    · simp only [size,c,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      change |(A j i k).eval s - (A j i k).eval t| ≤ _
      rw [Aff.eval,Aff.eval,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [← mul_sub,abs_mul]
      simp only [eq_ratCast]
      gcongr
      exact h l
    exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (f := c) (fun i _ => by unfold c; positivity) (Finset.mem_univ j)).trans hL.le) ha
  obtain ⟨R,hr⟩ := exists_nat_gt ((L:ℝ) + ∑ j, ‖atPoint A 0 j‖)
  refine ⟨R,L,⟨?_,bound⟩⟩
  intro s hs i
  have he := bound s 0 zero_le_one (fun l => by
    simpa only [Pi.zero_apply,sub_zero,abs_of_nonneg (show 0 ≤ s l from hs.1 l)] using
      (show s l ≤ 1 from hs.2 l)) i
  rw [mul_one] at he
  apply le_trans _ hr.le
  exact (norm_le_norm_sub_add (atPoint A s i) (atPoint A 0 i)).trans
    (add_le_add he (Finset.single_le_sum (f := fun j => ‖atPoint A 0 j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)))

def linearError (R L N k : ℕ) := k * N * (1 + N*R)^k * L

variable [NeZero n]

theorem perturb {U V : Family m n} {D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ i, ‖U i‖ ≤ (R:ℝ)) (hv : ∀ i, ‖V i‖ ≤ (R:ℝ))
    (d : ∀ i, ‖U i - V i‖ ≤ D)
    {h : ℝ} (hh : 0 ≤ h) (hn : h ≤ (N:ℝ)) {X : Mat n ℝ} (hx : X ∈ grid U h k) :
    ‖X‖ ≤ (1+(N:ℝ)*R)^k ∧ ∃ Y ∈ grid V h k,
      ‖X-Y‖ ≤ k * (N:ℝ) * (1+(N:ℝ)*R)^k * D := by
  let B := (1 + (N:ℝ)*R)
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ B := zero_le_one.trans hb
  have bound {M : Mat n ℝ} (a : ‖M‖ ≤ (R:ℝ)) : ‖step h M‖ ≤ B := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    exact add_le_add_right (mul_le_mul hn a (norm_nonneg _) (by positivity)) _
  induction k generalizing X with
  | zero =>
    obtain rfl : X = 1 := hx
    exact ⟨by simp,1,by simp [grid],by simp⟩
  | succ k ih =>
    obtain ⟨i,M,hm,rfl⟩ := hx
    obtain ⟨hm',Y,hy,hd⟩ := ih hm
    have e : ‖step h (U i) - step h (V i)‖ ≤ (N:ℝ)*D := by
      rw [step,step,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
      exact mul_le_mul hn (d i) (norm_nonneg _) (by positivity)
    refine ⟨(norm_mul_le _ _).trans ((mul_le_mul (bound (hu i)) hm' (norm_nonneg _) hp).trans_eq
      (pow_succ' _ _).symm),_,⟨i,Y,hy,rfl⟩,?_⟩
    let W := step h (U i)
    let Z := step h (V i)
    rw [show W*M - Z*Y = (W-Z)*M + Z*(M-Y) by rw [sub_mul,mul_sub,sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul e hm' (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul (bound (hv i)) hd (norm_nonneg _) hp))).trans ?_)
    have g := mul_le_mul_of_nonneg_right hb (show 0 ≤ (N:ℝ)*D*B^k by positivity)
    change _ ≤ _ * (N:ℝ) * B^(k+1) * D
    rw [Nat.cast_succ,pow_succ]
    change (N:ℝ)*D*B^k + B*(k*(N:ℝ)*B^k*D) ≤ _
    linarith

omit [NeZero n] in
theorem size_close {M N : Mat n ℝ} {u : ℝ} (h : ‖M-N‖ ≤ u) :
    size M ≤ size N + (n:ℝ)^2 * u := by
  have e : size M ≤ size N + size (M-N) := by
    simp only [size,← Finset.sum_add_distrib,Matrix.sub_apply]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa [add_sub_cancel] using abs_add_le (N i j) (M i j - N i j)
  exact e.trans (add_le_add_right ((size_le _).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))) _)


theorem compare {s t : Point p} {a : ℚ} (h : Control A R L) (hs : s ∈ cube p) (ht : t ∈ cube p)
    (ha : 0 < a) (d : ∀ i, |s i - t i| < (a:ℝ)) (hk : 0 < k)
    {X : Mat n ℝ} (hx : X ∈ grid (atPoint A s) (N/(k:ℝ)) k) :
    ∃ Y ∈ grid (atPoint A t) (N/(k:ℝ)) k, ‖X-Y‖ ≤ ((linearError R L N k : ℚ) * a : ℚ) := by
  have dk := div_le_self (Nat.cast_nonneg (α := ℝ) N) (show (1:ℝ) ≤ k by exact_mod_cast hk)
  obtain ⟨Y,hy,b⟩ := (perturb (by positivity) (h.radius _ hs) (h.radius _ ht)
    (h.slope s t (show 0 ≤ (a:ℝ) by positivity) (fun _ => (d _).le)) (by positivity) dk hx).2
  refine ⟨Y,hy,b.trans_eq ?_⟩
  simp only [linearError]
  push_cast
  ring

omit [NeZero n] in
theorem approximate {s : Point p} (hs : s ∈ cube p) {a : ℚ} (ha : 0 < a) :
    ∃ q : Center p, pt q ∈ cube p ∧ ∀ i, |s i - pt q i| < (a:ℝ) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have pick (i : Fin p) : ∃ y : ℚ, (y:ℝ) ∈ Icc (0:ℝ) 1 ∧ |s i - y| < (a:ℝ) := by
    rcases (show s i ≤ 1 from hs.2 i).eq_or_lt with e|e
    · exact ⟨1,by simpa [e]⟩
    obtain ⟨y,hy,z⟩ := exists_rat_btwn (lt_min e (lt_add_of_pos_right (s i) ha'))
    obtain ⟨hz1,hz2⟩ := lt_min_iff.mp z
    exact ⟨y,⟨(show 0 ≤ s i from hs.1 i).trans hy.le,hz1.le⟩,
      abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose q hq h using pick
  exact ⟨q,⟨fun i => (hq i).1,fun i => (hq i).2⟩,h⟩

theorem near {s : Point p} (hs : s ∈ cube p) (R L N k : ℕ)
    {C δ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ) :
    ∃ q : Center p, ∃ a : ℚ, pt q ∈ cube p ∧ 0 < a ∧ InRecord (window q a) s ∧
      C * (↑((linearError R L N k:ℚ) * a) : ℝ) < δ := by
  let W := C * (linearError R L N k : ℝ)
  have hw : 0 < W+1 := by unfold W; positivity
  obtain ⟨a,ha,e⟩ := exists_rat_btwn (div_pos hd hw)
  have hq : 0 < a := by exact_mod_cast ha
  obtain ⟨q,hq',h⟩ := approximate hs hq
  refine ⟨q,a,hq',hq,inWindow.mpr h,?_⟩
  rw [Rat.cast_mul,Rat.cast_natCast,← mul_assoc]
  apply lt_trans _ ((lt_div_iff₀' hw).mp e)
  exact mul_lt_mul_of_pos_right (lt_add_one _) ha

end SwitchingUES.Supplement.Regions
