module

public import SwitchingSupplement.Proof.OpenLie
public import SwitchingSupplement.Proof.Observable

/-! Directed rank-one couplings at a common reference coordinate and generation of all matrix units. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils
open Matrix (vecMulVec)
variable {V : Type} [Fintype V]

abbrev Sq (V : Type) := Matrix V V ℝ
abbrev Sub (V : Type) [Fintype V] := LieSubalgebra ℝ (Sq V)

def J (x y : Vec V) : Sq V := vecMulVec x y - vecMulVec y x
def W (i j : V) : Sq V := J (pin i) (pin j)
def E (i j : V) : Sq V := vecMulVec (pin i) (pin j)
def ad (M T : Sq V) := M*T-T*M

variable {L : Sub V} {M T : Sq V}
theorem comm (m : M ∈ L) (t : T ∈ L) : ad M T ∈ L := L.lie_mem m t
theorem cancel {r : ℝ} (h : r ≠ 0) (m : r • M ∈ L) : M ∈ L :=
  (L.toSubmodule.smul_mem_iff h).mp m

theorem ad_outer (M : Sq V) (x y : Vec V) : ad M (vecMulVec x y) =
    vecMulVec (M.mulVec x) y - vecMulVec x (M.transpose.mulVec y) := by
  rw [ad,Matrix.vecMulVec_mul,Matrix.mul_vecMulVec,Matrix.mulVec_transpose]

theorem ad_sub (M N P : Sq V) : ad M (N-P) = ad M N - ad M P := by
  simp only [ad,mul_sub,sub_mul]
  abel

theorem ad_add (M N P : Sq V) : ad M (N+P) = ad M N + ad M P := by
  simp only [ad,mul_add,add_mul]
  abel

theorem ad_smul (M : Sq V) (c : ℝ) (N : Sq V) : ad M (c • N) = c • ad M N := by
  rw [ad,ad,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem ad_sum {ι : Type} (M : Sq V) (s : Finset ι) (N : ι → Sq V) :
    ad M (∑ i ∈ s, N i) = ∑ i ∈ s, ad M (N i) := by
  simp only [ad,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem ad_J (s : M.transpose = -M) (x y : Vec V) :
    ad M (J x y) = J (M.mulVec x) y + J x (M.mulVec y) := by
  simp only [J,ad_sub,ad_outer,s,Matrix.neg_mulVec,Matrix.vecMulVec_neg]
  abel

omit [Fintype V] in
theorem J_skew (x y : Vec V) : (J x y).transpose = -J x y := by
  rw [J,Matrix.transpose_sub,Matrix.transpose_vecMulVec,Matrix.transpose_vecMulVec,neg_sub]

omit [Fintype V] in
theorem J_mul (c : ℝ) (x y : Vec V) : J (c • x) y = c • J x y := by
  rw [J,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,J,smul_sub]

omit [Fintype V] in
@[simp] theorem J_zero (x : Vec V) : J x 0 = 0 := by simp [J]
omit [Fintype V] in
@[simp] theorem zero_J (x : Vec V) : J 0 x = 0 := by simp [J]

theorem pin_dot (i : V) (x : Vec V) : pin i ⬝ᵥ x = x i := by simp [pin,dotProduct,ite_mul]

theorem dot_pin (i : V) (x : Vec V) : x ⬝ᵥ pin i = x i := by simp [pin,dotProduct,mul_ite]

theorem col (M : Sq V) (i : V) : M.mulVec (pin i) = fun j => M j i :=
  funext fun _ => dot_pin _ _

theorem action (x y z : Vec V) : (J x y).mulVec z = (y ⬝ᵥ z) • x - (x ⬝ᵥ z) • y := by
  rw [J,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_comm]

theorem wedge (i j : V) (x : Vec V) : (W i j).mulVec x = x j • pin i - x i • pin j := by
  rw [W,action,pin_dot,pin_dot]

def available (L : Sub V) (a : V) : Submodule ℝ (Vec V) where
  carrier := {x | vecMulVec (pin a) x ∈ L ∧ vecMulVec x (pin a) ∈ L}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq,Matrix.add_vecMulVec,Matrix.vecMulVec_add]
    exact ⟨L.add_mem hx.1 hy.1,L.add_mem hx.2 hy.2⟩
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul]
    exact ⟨L.smul_mem c hx.1,L.smul_mem c hx.2⟩

theorem carry {a : V} (m : M ∈ L) (u : M.mulVec (pin a) = 0)
    (v : M.transpose.mulVec (pin a) = 0) {x : Vec V} (h : x ∈ available L a)
    (s : M.transpose.mulVec x = - M.mulVec x) : M.mulVec x ∈ available L a := by
  have p := comm m h.1
  have q := comm m h.2
  rw [ad_outer,u,s,Matrix.zero_vecMulVec,Matrix.vecMulVec_neg,zero_sub,neg_neg] at p
  rw [ad_outer,v,Matrix.vecMulVec_zero,sub_zero] at q
  exact ⟨p,q⟩

theorem carry_skew {a : V} (m : M ∈ L) (u : M.mulVec (pin a) = 0)
    (s : M.transpose = - M) {x : Vec V} (h : x ∈ available L a) : M.mulVec x ∈ available L a :=
  carry m u (by rw [s,Matrix.neg_mulVec,u,neg_zero]) h (by rw [s,Matrix.neg_mulVec])

theorem separate {a b : V} (m : M ∈ L) (h : W b a ∈ L)
    (p : M.mulVec (pin a) = 0) (q : M.transpose.mulVec (pin a) = 0)
    (r : M.mulVec (pin b) = -pin b) (t : M.transpose.mulVec (pin b) = -pin b) :
    pin b ∈ available L a := by
  have z := comm m h
  rw [W,J,ad_sub,ad_outer,ad_outer,p,q,r,t,Matrix.zero_vecMulVec,Matrix.vecMulVec_zero,
    Matrix.neg_vecMulVec,Matrix.vecMulVec_neg] at z
  rw [W,J] at h
  constructor
  · have k := L.sub_mem (L.neg_mem h) z
    apply cancel (show (2:ℝ) ≠ 0 by norm_num)
    rw [two_smul]
    convert k using 1
    abel
  have k := L.sub_mem h z
  apply cancel (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_smul]
  convert k using 1
  abel


theorem units {a : V} (h : ∀ i, i ≠ a → pin i ∈ available L a) (i j : V) :
    E i j - pin i j • E a a ∈ L := by
  by_cases e : i = a
  · subst i
    by_cases u : j = a
    · subst j; simp [pin]
    rw [show pin a j = 0 by simp [pin,u],zero_smul,sub_zero]
    exact (h j u).1
  by_cases u : j = a
  · subst j
    rw [show pin i a = 0 by simp [pin,Ne.symm e],zero_smul,sub_zero]
    exact (h i e).2
  have z := comm (h i e).2 (h j u).1
  rw [ad,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul,Matrix.vecMulVec_smul,pin_dot,pin_dot,
    show pin a a = 1 by simp [pin],one_smul] at z
  exact z

theorem traceless {a : V} (h : ∀ i, i ≠ a → pin i ∈ available L a) (M : Sq V) :
    M - M.trace • E a a ∈ L := by
  have e : ∑ i, ∑ j, M i j • E i j = M := by
    ext k l
    simp [Matrix.sum_apply,E,Matrix.vecMulVec_apply,pin,mul_ite]
  have r : ∑ i, ∑ j, M i j • (pin i j • E a a) = M.trace • E a a := by
    simp_rw [smul_smul,← Finset.sum_smul]
    simp [pin,mul_ite,Matrix.trace]
  rw [← r]
  conv_rhs => lhs; rw [← e]
  simp only [← Finset.sum_sub_distrib,← smul_sub]
  exact L.toSubmodule.sum_mem fun i _ => L.toSubmodule.sum_mem fun j _ =>
    L.smul_mem _ (units h i j)

theorem full_of_available {a : V} (h : ∀ i, i ≠ a → pin i ∈ available L a)
    (m : M ∈ L) (t : M.trace ≠ 0) : L = ⊤ := by
  have e := L.sub_mem m (traceless h M)
  rw [sub_sub_cancel] at e
  have g := cancel t e
  apply eq_top_iff.mpr
  intro N _
  exact sub_add_cancel N (N.trace • E a a) ▸ L.add_mem (traceless h N) (L.smul_mem _ g)

end SwitchingUES.Supplement.Tag
