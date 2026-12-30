module

public import SwitchingSupplement.Proof.Clauses

/-! Addressing one coordinate by a disjoint dyadic band and making comparisons independent of the prior register. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers FeedbackProof FeedbackProof.Eff Computable

def up (b : Bool) (x : I) : I :=
  ⟨((if b then 1 else 0) + x.val)/2, by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
      constructor <;> linarith [x.property.1,x.property.2]⟩

theorem up_inj (b : Bool) : Function.Injective (up b) := by
  intro x y h
  exact Subtype.ext (add_left_cancel ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
    (congrArg Subtype.val h)))

def loadBits (w : List Bool) (x : I) := w.foldr up x
def endpoint (w : List Bool) (x : ℚ) := w.foldr (fun b q => ((if b then 1 else 0)+q)/2) x

theorem load_spec (w : List Bool) (x : I) :
    (loadBits w x).val = (endpoint w 0 : ℝ) + x.val / 2^w.length ∧
    (endpoint w 1 : ℝ) = (endpoint w 0 : ℝ) + 1 / 2^w.length := by
  induction w with
  | nil => simp [loadBits,endpoint]
  | cons b w ih =>
    change (((if b then 1 else 0):ℝ) + (loadBits w x).val) / 2 = _ ∧ _
    simp only [endpoint] at ih ⊢
    simp only [ih.1,List.length_cons,List.foldr_cons,Rat.cast_div,Rat.cast_add,
      apply_ite Rat.cast,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,ih.2,pow_succ]
    constructor <;> ring

theorem loaded (w : List Bool) (x : I) :
    (loadBits w x).val ∈ Icc (endpoint w 0 : ℝ) (endpoint w 1 : ℝ) := by
  rw [(load_spec w x).1,(load_spec w x).2]
  exact ⟨le_add_of_nonneg_right (div_nonneg x.property.1 (by positivity)),
    add_le_add_right (div_le_div_of_nonneg_right x.property.2 (by positivity)) _⟩

theorem cover (n : ℕ) (x : I) : ∃ w, w.length = n ∧
    x.val ∈ Icc (endpoint w 0:ℝ) (endpoint w 1:ℝ) := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,by simp [endpoint]⟩
  | succ n ih =>
    have h : ∃ b y, up b y = x := by
      rcases le_total (2*x.val) 1 with h|h
      · exact ⟨false,⟨2*x.val,mul_nonneg (by norm_num) x.property.1,h⟩,Subtype.ext (by simp [up])⟩
      exact ⟨true,⟨2*x.val-1,sub_nonneg.mpr h,by linarith [x.property.2]⟩,Subtype.ext
        (by simp [up])⟩
    obtain ⟨b,y,rfl⟩ := h
    obtain ⟨w,hw,hl,hu⟩ := ih y
    refine ⟨b::w,by simp [hw],?_⟩
    cases b <;> simp [endpoint,up] at hl hu ⊢ <;> constructor <;> linarith

theorem narrow {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (h : l < r) :
    ∃ w, l < (endpoint w 0:ℝ) ∧ (endpoint w 1:ℝ) < r := by
  let x : I := ⟨(l+r)/2,by constructor <;> linarith⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (by linarith : 0 < (r-l)/2) (by norm_num : (2:ℝ)⁻¹ < 1)
  rw [inv_pow,← one_div] at hn
  obtain ⟨w,rfl,hw,hq⟩ := cover n x
  have e := (load_spec w x).2
  change (endpoint w 0:ℝ) ≤ (l+r)/2 at hw
  change (l+r)/2 ≤ (endpoint w 1:ℝ) at hq
  exact ⟨w,by linarith,by linarith⟩

def width (i : ℕ) : ℚ := 1 / 2^i
def lane (i : ℕ) : Set ℝ := Icc (11*(width i:ℝ)/16) (15*(width i:ℝ)/16)
def level (c s : ℝ) := (12+2*s)*c/16
def limit (i : ℕ) (q : ℚ) := (12 + 2*q)*width i/16

theorem width_pos (i : ℕ) : 0 < (width i:ℝ) := by unfold width; positivity

theorem width_le (i : ℕ) : (width i:ℝ) ≤ 1 := by
  simp only [width,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem lane_unique {i j : ℕ} {x : ℝ} (a : x ∈ lane i) (b : x ∈ lane j) : i = j := by
  have aux {u v : ℕ} (hu : x ∈ lane u) (hv : x ∈ lane v) (h : u < v) : False := by
    have r : (width v:ℝ) ≤ (width u:ℝ)/2 := by
      simp only [width,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
      rw [div_div,pow_succ (2:ℝ) u |>.symm]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
    linarith [hu.1,hv.2,width_pos u]
  exact le_antisymm (le_of_not_gt (aux b a)) (le_of_not_gt (aux a b))

end SwitchingUES.Supplement.Scanner
