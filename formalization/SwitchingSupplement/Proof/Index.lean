module

public import SwitchingSupplement.Proof.Flux

/-! The doubled Cauchy index, with singular common roots assigned by multiplicity. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial

def jump (f g : UP) (x : ℝ) : ℚ :=
  if g.rootMultiplicity x < f.rootMultiplicity x then delta (f*g) x else 0

def roots (f : UP) := f.roots.toFinset

def index (f g : UP) := ∑ x ∈ roots f, jump f g x

@[simp] theorem index_left_zero (g : UP) : index 0 g = 0 := by simp [index,roots]
@[simp] theorem index_right_zero (f : UP) : index f 0 = 0 := by simp [index,jump]

theorem roots_spec {f : UP} (h : f ≠ 0) {x : ℝ} : x ∈ roots f ↔ f.eval x = 0 := by
  rw [roots,Multiset.mem_toFinset,mem_roots h,IsRoot]

theorem absent {f : UP} (g : UP) {x : ℝ} (h : x ∉ roots f) : jump f g x = 0 := by
  by_cases a : f = 0
  · simp [jump,a]
  have e := rootMultiplicity_eq_zero (show ¬f.IsRoot x from mt (roots_spec a).mpr h)
  simp [jump,e]

theorem index_sum {S : Finset ℝ} {f : UP} (g : UP) (h : roots f ⊆ S) :
    index f g = ∑ x ∈ S, jump f g x := Finset.sum_subset h (fun _ _ ha => absent g ha)

theorem balanced {f g : UP} {x : ℝ} (e : f.rootMultiplicity x = g.rootMultiplicity x) :
    delta (f*g) x = 0 := by
  by_cases a : f = 0
  · simp [a]
  by_cases b : g = 0
  · simp [b]
  obtain ⟨p,hp,h⟩ := factor f x a
  obtain ⟨q,hq,k⟩ := factor g x b
  rw [delta,east_mul,west_mul,hp,hq,east_factor h,east_factor k,west_factor h,west_factor k,e]
  have u : (-1:ℚ) ^ g.rootMultiplicity x * (-1:ℚ) ^ g.rootMultiplicity x = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [mul_mul_mul_comm,u,one_mul,sub_self]

theorem exchange (f g : UP) (x : ℝ) : jump f g x + jump g f x = delta (f*g) x := by
  unfold jump
  rw [mul_comm g f]
  rcases lt_trichotomy (f.rootMultiplicity x) (g.rootMultiplicity x) with a|a|a
  · simp [a,a.not_gt]
  · simp [a,balanced a]
  simp [a,a.not_gt]

theorem reciprocity (f g : UP) :
    index f g + index g f = high f * high g - low f * low g := by
  rw [← high_mul,← low_mul]
  by_cases h : f*g = 0
  · rw [h]
    rcases mul_eq_zero.mp h with rfl|rfl <;> simp [high,low]
  have a := left_ne_zero_of_mul h
  have b := right_ne_zero_of_mul h
  rw [index_sum g (Finset.subset_union_left (s₂ := roots g)),
    index_sum f (Finset.subset_union_right (s₁ := roots f)),← Finset.sum_add_distrib]
  simp only [exchange]
  apply telescope
  intro x hx
  simp only [Finset.mem_union,roots_spec a,roots_spec b] at hx
  rw [eval_mul]
  exact mul_ne_zero (not_or.mp hx).1 (not_or.mp hx).2

theorem mult_factor {p : UP} {x : ℝ} (h : p.eval x ≠ 0) (k : ℕ) :
    ((X - C x)^k * p).rootMultiplicity x = k := by
  have hp : p ≠ 0 := fun e => h (by rw [e,eval_zero])
  rw [mul_comm,rootMultiplicity_mul_X_sub_C_pow hp,rootMultiplicity_eq_zero h,zero_add]

theorem perturb_aux {f g : UP} {x : ℝ} (h : jump f g x ≠ 0) (b : UP) :
    jump f (g + b * f) x = jump f g x := by
  have hlt : g.rootMultiplicity x < f.rootMultiplicity x := by
    by_contra h'
    simp [jump,h'] at h
  have hf : f ≠ 0 := by intro e; simp [e] at hlt
  have hg : g ≠ 0 := by intro e; simp [e,jump] at h
  obtain ⟨p,hp,hp'⟩ := factor f x hf
  obtain ⟨q,hq,hq'⟩ := factor g x hg
  let k := f.rootMultiplicity x - g.rootMultiplicity x
  let a := q + b * ((X - C x)^k * p)
  have e : a.eval x = q.eval x := by
    simp [a,zero_pow (show k ≠ 0 from (Nat.sub_pos_of_lt hlt).ne')]
  have ha : a.eval x ≠ 0 := e ▸ hq'
  have eq : g + b * f = (X - C x)^g.rootMultiplicity x * a := by
    calc
      _ = (X - C x)^g.rootMultiplicity x * q + b * ((X - C x)^(g.rootMultiplicity x+k) * p) := by
        rw [show g.rootMultiplicity x + k = f.rootMultiplicity x by unfold k; omega,← hp,← hq]
      _ = _ := by rw [pow_add]; unfold a; ring
  rw [jump,jump,eq,mult_factor ha,ite_eq_left hlt,ite_eq_left hlt,delta,delta,
    east_mul,west_mul,east_mul f g,west_mul f g,east_factor ha,west_factor ha,e]
  conv_rhs => rw [hq,east_factor hq',west_factor hq']

theorem perturb (f g b : UP) : index f (g + b*f) = index f g := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : jump f g x = 0
  · by_cases a : jump f (g+b*f) x = 0
    · exact a.trans h.symm
    simpa only [neg_mul,add_neg_cancel_right] using (perturb_aux a (-b)).symm
  exact perturb_aux h b

theorem rescale {a : ℝ} (ha : 0 < a) (f g : UP) : index f (C a * g) = index f g := by
  apply Finset.sum_congr rfl
  intro x _
  have e : (C a).eval x ≠ 0 := by simpa using ha.ne'
  rw [jump,jump,rootMultiplicity_C_mul ha.ne']
  simp only [delta,east_mul,west_mul,(regular e).1,(regular e).2,eval_C,sg_pos ha,one_mul]

end SwitchingUES.Supplement.QE
