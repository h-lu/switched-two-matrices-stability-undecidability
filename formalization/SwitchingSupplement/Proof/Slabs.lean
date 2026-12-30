module

public import SwitchingSupplement.Proof.OpenRegions

/-! Disjoint closed slabs, first-coordinate substitution, and the accumulation face. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Slabs


open Nat.Partrec (Code)

variable {d e f : ℕ} {s t : Point (d+1)}

theorem bounds (e : ℕ) : 0 < (left e:ℝ) ∧ (left e:ℝ) < (right e:ℝ) ∧ (right e:ℝ) ≤ 1 := by
  have h : (4:ℝ) ≤ 2^(e+2) :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  simp only [left,right,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  refine ⟨by positivity,?_,(div_le_one (by positivity)).mpr (by linarith)⟩
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem separated (h : e < f) : (right f:ℝ) < (left e:ℝ) := by
  simp only [left,right,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num) (show e+3 ≤ f+2 by omega))
  rw [show e + 3 = e + 1 + 2 from rfl,pow_add (2:ℝ) (e+1) 2]
  nlinarith [show (0:ℝ) < 2^(e+1) by positivity]

theorem first (e : ℕ) (hs : s ∈ cube (d+1)) :
    slab e s 0 ∈ Icc (left e:ℝ) (right e:ℝ) := by
  simp only [slab,ite_true,Rat.cast_sub,mem_Icc]
  have h := (bounds e).2.1
  have a : 0 ≤ s 0 := hs.1 _
  have b : s 0 ≤ 1 := hs.2 _
  constructor <;> nlinarith

theorem into (e : ℕ) (hs : s ∈ cube (d+1)) : slab e s ∈ cube (d+1) := by
  obtain ⟨hl,_,hr⟩ := bounds e
  obtain ⟨a,b⟩ := first e hs
  constructor
  · intro i
    by_cases hi : i = 0
    · subst i; exact hl.le.trans a
    simp only [slab,hi,ite_false]
    exact hs.1 i
  intro i
  by_cases hi : i = 0
  · subst i; exact b.trans hr
  simp only [slab,hi,ite_false]
  exact hs.2 i

theorem unique (hs : s ∈ cube (d+1)) (ht : t ∈ cube (d+1)) (h : slab e s = slab f t) :
    e = f ∧ s = t := by
  have he : e = f := by
    have a := first e hs
    have b := first f ht
    rw [h] at a
    exact le_antisymm (le_of_not_gt fun q => (separated q).not_ge (b.1.trans a.2))
      (le_of_not_gt fun q => (separated q).not_ge (a.1.trans b.2))
  subst f
  refine ⟨rfl, funext fun i => ?_⟩
  have a := congrFun h i
  by_cases hi : i = 0
  · subst i
    simp only [slab,ite_true,Rat.cast_sub,add_right_inj] at a
    exact mul_left_cancel₀ (sub_pos.mpr (bounds e).2.1).ne' a
  simpa only [slab,hi,ite_false] using a

theorem restriction (hs : s ∈ cube (d+1)) :
    slab e s ∈ universalClosed d ↔ s ∈ closedAt (d+1) e := by
  constructor
  · rintro (⟨_,h⟩|h)
    · exact (((bounds e).1.trans_le (first e hs).1).ne' h).elim
    obtain ⟨f,t,ht,q⟩ := mem_iUnion.mp h
    obtain ⟨rfl,rfl⟩ := unique hs ht.1 q.symm
    exact ht
  exact fun h => .inr (mem_iUnion.mpr ⟨e,s,h,rfl⟩)

theorem universal_subset (d : ℕ) : universalClosed d ⊆ cube (d+1) := by
  rintro s (⟨hs,_⟩|h)
  · exact hs
  obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
  exact into e ht.1

def single (a : ℝ) : Point 1 := fun _ => a

theorem mem_single {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : single a ∈ cube 1 :=
  ⟨fun _ => ha.1,fun _ => ha.2⟩

theorem reduction (z : Code × ℕ) :
    single (midpoint z : ℝ) ∈ universalClosed 0 ↔ ¬(z.1.eval z.2).Dom := by
  let e := (boxProgram z).encodeCode
  have h : single (midpoint z : ℝ) = slab e (single (1/2)) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp only [slab,single,ite_true,Rat.cast_sub]
    have he : midpoint z = (left e + right e)/2 := (slabMidpoint e).1
    rw [he,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    ring
  have hs := mem_single (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  rw [h,restriction (d := 0) hs]
  constructor
  · rintro ⟨_,hn⟩ a
    exact hn ⟨hs,0,(enumerateBox z 0).mpr ⟨a,rfl⟩,.inl ⟨rfl,fun i => by norm_num [single]⟩⟩
  rintro hn
  refine ⟨hs,?_⟩
  rintro ⟨_,r,hr,_⟩
  exact hn ((enumerateBox z r).mp hr).1

end SwitchingUES.Supplement.Slabs
