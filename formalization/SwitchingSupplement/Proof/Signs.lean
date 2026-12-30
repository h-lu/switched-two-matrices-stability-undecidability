module

public import SwitchingSupplement.Proof.Model
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Topology.Algebra.Polynomial

/-! One-sided signs and signs at infinity for the real polynomial decision procedure. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial
abbrev UP := ℝ[X]

def sg (x : ℝ) : ℚ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by simp [sg,h]
theorem sg_neg {x : ℝ} (h : x < 0) : sg x = -1 := by simp [sg,h,h.not_gt]
@[simp] theorem sg_zero : sg 0 = 0 := by simp [sg]
@[simp] theorem sg_one : sg 1 = 1 := sg_pos zero_lt_one

theorem sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by
  rcases lt_trichotomy 0 x with a|a|a <;> rcases lt_trichotomy 0 y with b|b|b
  · rw [sg_pos (mul_pos a b),sg_pos a,sg_pos b,one_mul]
  · simp [← b]
  · rw [sg_neg (mul_neg_of_pos_of_neg a b),sg_pos a,sg_neg b,one_mul]
  · simp [← a]
  · simp [← a]
  · simp [← a]
  · rw [sg_neg (mul_neg_of_neg_of_pos a b),sg_neg a,sg_pos b,mul_one]
  · simp [← b]
  · rw [sg_pos (mul_pos_of_neg_of_neg a b),sg_neg a,sg_neg b,neg_mul_neg,one_mul]

@[simp] theorem sg_negate (x : ℝ) : sg (-x) = -sg x := by
  simpa only [neg_one_mul,sg_one] using
    (sg_mul (-1) x).trans (congrArg (· * sg x) (sg_neg (show (-1:ℝ) < 0 by norm_num)))

theorem sg_pow (x : ℝ) (k : ℕ) : sg (x^k) = sg x ^ k := by
  induction k with
  | zero => simp
  | succ k h => rw [pow_succ,sg_mul,h,pow_succ]

theorem sg_sq {x : ℝ} (h : x ≠ 0) : sg x * sg x = 1 := by
  rw [← sg_mul,← sq,sg_pos (sq_pos_of_ne_zero h)]

@[simp] theorem sg_eq_zero {x : ℝ} : sg x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with a|a|a
  · simp [sg_neg a,a.ne]
  · simp [a]
  simp [sg_pos a,a.ne']

@[simp] theorem sg_eq_one {x : ℝ} : sg x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with a|a|a
  · norm_num [sg_neg a,a.not_gt]
  · simp [a]
  simp [sg_pos a,a]

theorem neighborhood (p : UP) (x : ℝ) (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sg (p.eval y) = sg (p.eval x) := by
  rcases h.lt_or_gt with a|a
  · filter_upwards [p.continuous.continuousAt.eventually (gt_mem_nhds a)] with y hy
    rw [sg_neg hy,sg_neg a]
  filter_upwards [p.continuous.continuousAt.eventually (lt_mem_nhds a)] with y hy
  rw [sg_pos hy,sg_pos a]

def high (p : UP) := sg p.leadingCoeff
def low (p : UP) := high p * (-1)^p.natDegree

theorem high_eq (p : UP) : ∀ᶠ x in atTop, sg (p.eval x) = high p := by
  unfold high
  by_cases h : p.natDegree = 0
  · have e : ∀ x, p.eval x = p.leadingCoeff := fun x => by
      unfold leadingCoeff
      rw [h]
      exact (congrArg (eval x) (eq_C_of_natDegree_eq_zero h)).trans eval_C
    exact Eventually.of_forall fun x => congrArg sg (e x)
  have d : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  rcases le_total 0 p.leadingCoeff with a | a
  · have hn := (tendsto_atTop_of_leadingCoeff_nonneg d a).eventually_gt_atTop 0
    filter_upwards [hn] with x hx
    rw [sg_pos hx,sg_pos (a.lt_of_ne fun e => h (by rw [leadingCoeff_eq_zero.mp e.symm]; simp))]
  have hn := (tendsto_atTop_of_leadingCoeff_nonneg (P := -p) (by simpa) (by simpa)).eventually_gt_atTop 0
  filter_upwards [hn] with x hx
  rw [eval_neg,neg_pos] at hx
  rw [sg_neg hx,sg_neg (a.lt_of_ne fun e => h (by rw [leadingCoeff_eq_zero.mp e]; simp))]

theorem low_eq (p : UP) : ∀ᶠ x in atBot, sg (p.eval x) = low p := by
  have e : high (p.comp (-X)) = low p := by
    rw [low,high,high,leadingCoeff_comp (by simp),sg_mul,sg_pow,leadingCoeff_neg,leadingCoeff_X,
      sg_negate,sg_one]
  have h := tendsto_neg_atBot_atTop.eventually (high_eq (p.comp (-X)))
  simpa only [eval_comp,eval_neg,eval_X,neg_neg,e] using h

theorem factor (p : UP) (x : ℝ) (h : p ≠ 0) :
    ∃ q : UP, p = (X - C x)^p.rootMultiplicity x * q ∧ q.eval x ≠ 0 := by
  obtain ⟨q,e,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h x
  exact ⟨q,e,mt dvd_iff_isRoot.mpr hq⟩

theorem side_exists (p : UP) (x : ℝ) :
    ∃ a b : ℚ, (∀ᶠ y in 𝓝[<] x, sg (p.eval y) = a) ∧ (∀ᶠ y in 𝓝[>] x, sg (p.eval y) = b) := by
  by_cases h : p = 0
  · exact ⟨0,0,by simp [h]⟩
  obtain ⟨q,e,hq⟩ := factor p x h
  refine ⟨(-1)^p.rootMultiplicity x * sg (q.eval x),sg (q.eval x),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,(neighborhood _ _ hq).filter_mono
      (nhdsWithin_le_nhds (a := x))] with y hy hey
    conv_lhs => rw [e]
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,sg_neg (sub_neg.mpr hy),hey]
  filter_upwards [self_mem_nhdsWithin,(neighborhood _ _ hq).filter_mono
    (nhdsWithin_le_nhds (a := x))] with y hy hey
  conv_lhs => rw [e]
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,sg_pos (sub_pos.mpr hy),one_pow,one_mul,hey]

def west (p : UP) (x : ℝ) := (side_exists p x).choose
def east (p : UP) (x : ℝ) := (side_exists p x).choose_spec.choose

theorem west_eq (p : UP) (x : ℝ) : ∀ᶠ y in 𝓝[<] x, sg (p.eval y) = west p x :=
  (side_exists p x).choose_spec.choose_spec.1

theorem east_eq (p : UP) (x : ℝ) : ∀ᶠ y in 𝓝[>] x, sg (p.eval y) = east p x :=
  (side_exists p x).choose_spec.choose_spec.2

def delta (p : UP) (x : ℝ) := east p x - west p x

end SwitchingUES.Supplement.QE
