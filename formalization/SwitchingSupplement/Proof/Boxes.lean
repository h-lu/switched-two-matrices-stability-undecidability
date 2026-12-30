module

public import SwitchingSupplement.Proof.Slabs
public import SwitchingUES.Proof.PolynomialGraph

/-! A uniform enumeration of finite disjunctions of closed rational coordinate tests for the master set. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Nat.Partrec (Code)
open FeedbackProof FeedbackProof.Eff Computable Tables
open Slabs

abbrev Atom := ℕ × Bool × ℚ

def below (j : ℕ) (q : ℚ) : Atom := (j,false,q)
def above (j : ℕ) (q : ℚ) : Atom := (j,true,q)

def Holds {p : ℕ} (s : Point p) (a : Atom) :=
  ∃ i : Fin p, i.val = a.1 ∧ if a.2.1 then (a.2.2:ℝ) ≤ s i else s i ≤ (a.2.2:ℝ)

def Pass {p : ℕ} (s : Point p) (l : List Atom) := ∃ a ∈ l, Holds s a

variable {d : ℕ} {s t : Point (d+1)} {e : ℕ}

@[simp] theorem pass_append (a b : List Atom) : Pass s (a++b) ↔ Pass s a ∨ Pass s b := by
  simp [Pass,or_and_right,exists_or]

@[simp] theorem pass_cons (a : Atom) (l : List Atom) :
    Pass s (a::l) ↔ Holds s a ∨ Pass s l := by
  simp [Pass,or_and_right,exists_or]

@[simp] theorem pass_nil : ¬ Pass s [] := by simp [Pass]

@[simp] theorem le_test (i : Fin (d+1)) (q : ℚ) : Holds s (below i q) ↔ s i ≤ (q:ℝ) := by
  simp [Holds,below,← Fin.ext_iff]

@[simp] theorem ge_test (i : Fin (d+1)) (q : ℚ) : Holds s (above i q) ↔ (q:ℝ) ≤ s i := by
  simp [Holds,above,← Fin.ext_iff]

@[simp] theorem le_zero (q : ℚ) : Holds s (below 0 q) ↔ s 0 ≤ (q:ℝ) := le_test 0 q

@[simp] theorem ge_zero (q : ℚ) : Holds s (above 0 q) ↔ (q:ℝ) ≤ s 0 := ge_test 0 q

def gap (m : ℕ) := below 0 (right m) ::
  (if m = 0 then [] else [above 0 (left (m-1))])

theorem gaps (hs : s ∈ cube (d+1)) :
    (∀ m, Pass s (gap m)) ↔ s 0 = 0 ∨ ∃ e, s 0 ∈ Icc (left e:ℝ) (right e:ℝ) := by
  constructor
  · intro h
    by_cases hz : s 0 = 0
    · exact .inl hz
    have hp : 0 < s 0 := lt_of_le_of_ne (hs.1 0) (Ne.symm hz)
    have ex : ∃ n, (left n:ℝ) ≤ s 0 := by
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (2:ℝ)⁻¹ < 1)
      refine ⟨n,?_⟩
      rw [left,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,one_div,← inv_pow]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ ≤ 1)
        (Nat.le_succ n)).trans hn.le
    classical
    let m := Nat.find ex
    have g := h m
    refine .inr ⟨m,Nat.find_spec ex,?_⟩
    by_cases hm : m = 0
    · simpa [gap,hm] using g
    simp [gap,hm] at g
    exact g.resolve_right (Nat.find_min ex (show m-1 < m by omega))
  rintro (hz|⟨e,h⟩) m
  · apply (pass_cons _ _).mpr
    exact .inl ((le_zero _).mpr (hz.trans_le ((bounds m).1.trans (bounds m).2.1).le))
  by_cases he : m ≤ e
  · apply (pass_cons _ _).mpr
    rw [le_zero]
    rcases he.eq_or_lt with rfl|h'
    · exact .inl h.2
    exact .inl (h.2.trans ((separated h').trans (bounds m).2.1).le)
  have hm : m ≠ 0 := by omega
  simp [gap,hm]
  right
  by_cases a : e = m-1
  · exact a ▸ h.1
  exact ((bounds _).2.1.trans (separated (show e < m-1 by omega))).le.trans h.1

theorem unmap (hs : s ∈ cube (d+1)) (he : s 0 ∈ Icc (left e:ℝ) (right e:ℝ)) :
    ∃ t ∈ cube (d+1), s = slab e t := by
  let x := (s 0 - left e) / ((right e : ℝ) - left e)
  have h := sub_pos.mpr (bounds e).2.1
  have a : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr he.1) h.le,
    (div_le_one h).mpr (by linarith [he.2])⟩
  refine ⟨Function.update s 0 x,⟨?_,?_⟩,?_⟩
  · intro i; by_cases hi : i = 0
    · subst i; simpa using a.1
    rw [Function.update_of_ne hi]; exact hs.1 _
  · intro i; by_cases hi : i = 0
    · subst i; simpa using a.2
    rw [Function.update_of_ne hi]; exact hs.2 _
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [slab,ite_true,Rat.cast_sub,Function.update_self,x,mul_div_cancel₀ _ h.ne']
    ring
  simp [slab,hi]

def shield (e : ℕ) := below 0 (right (e+1)) ::
  (if e = 0 then [] else [above 0 (left (e-1))])

theorem safe {f : ℕ} (ht : t ∈ cube (d+1)) :
    Pass (slab e t) (shield f) ↔ e ≠ f := by
  have h := first e ht
  by_cases he : e = f
  · subst f
    have hl := (separated (show e < e+1 by omega)).trans_le h.1
    by_cases hz : e = 0
    · simp [shield,hz] at hl ⊢; exact hl
    have hr := h.2.trans_lt (separated (show e-1 < e by omega))
    simp [shield,hz,hl,hr]
  have g : e < f ∨ f < e := lt_or_gt_of_ne he
  refine iff_of_true ?_ he
  rcases g with g|g
  · have hf : f ≠ 0 := by omega
    simp [shield,hf]
    right
    rcases (show e ≤ f-1 by omega).eq_or_lt with rfl | u
    · exact h.1
    exact ((bounds _).2.1.trans (separated u)).le.trans h.1
  apply (pass_cons _ _).mpr
  left
  rw [le_zero]
  rcases (show f+1 ≤ e from g).eq_or_lt with h' | u
  · rw [h']; exact h.2
  exact h.2.trans ((separated u).trans (bounds _).2.1).le

end SwitchingUES.Supplement.Scanner
