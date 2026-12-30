module

public import SwitchingSupplement.Proof.ReadRows

/-! Homogeneous rows replace a potentially infinite system. Two extra tensor slots implement multiplication of the rows by degree-two monomials. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical

variable {I : Type} {m n r : ℕ} {h : I} {x : I → ℂ} {L : Moment I}

theorem pure_read (p : Pure h x L) (w : Tuple n I) :
    L (word w) = pureVec n x w * L (X h ^ n) := by
  induction n generalizing L with
  | zero => simp [pureVec,word_zero]
  | succ n ih =>
    rw [word_succ,← slice_apply,p,LinearMap.smul_apply,smul_eq_mul,ih (p.cut h),
      slice_apply,← pow_succ',pureVec,pureVec,Fin.prod_univ_succ]
    exact (mul_assoc _ _ _).symm

variable [Fintype I]

theorem change_word (A : Matrix I I ℝ) (L : Moment I) (w : Tuple m I) :
    L (change A (word w)) = ∑ z : Tuple m I, (∏ i, (A (w i) (z i) : ℂ)) * L (word z) := by
  have e : change A (word w) =
      ∑ z : Tuple m I, C (∏ i, (A (w i) (z i) : ℂ)) * word z := by
    simp only [word,map_prod,change_X]
    rw [Fintype.prod_sum (κ := fun _ => I)]
    exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [C_mul',map_smul,smul_eq_mul]

theorem change_read (A : Matrix I I ℝ) (p : Pure h x L) (w : Tuple m I) :
    L (change A (word w)) = pureVec m (translate A x) w * L (X h ^ m) := by
  rw [change_word,pureVec]
  simp only [translate,Fintype.prod_sum (κ := fun _ => I),Finset.sum_mul,pure_read p,
    pureVec,Finset.prod_mul_distrib,mul_assoc]

def ideal (W : TestRows I m r) (U : MotionMatrix I) := pulled (range (rowPoly ∘ W)) U

theorem evaluate {U : MotionMatrix I} {W : TestRows I m r}
    (p : Pure h x L) (e : L (X h ^ m) ≠ 0) (u : Kills (ideal W U) L)
    {t : ℝ} (ht : 0 ≤ t) : zeroC W (pureVec m (translate (U t) x)) := by
  intro i
  have a : change (U t) (rowPoly (W i)) ∈ ideal W U :=
    Ideal.subset_span ⟨t,ht,_,⟨i,rfl⟩,rfl⟩
  have b := u _ a
  simp only [rowPoly,map_sum,map_smul,smul_eq_mul,change_read _ p,← mul_assoc,← Finset.sum_mul] at b
  exact (mul_eq_zero.mp b).resolve_right e

def insert (i j : I) (w : Tuple m I) : Tuple (m+2) I := Fin.cons i (Fin.cons j w)

def screen (W : TestRows I m r) (σ : I → ℚ) (T : Tensor (m+2) I) :=
  Symm T ∧ (∀ w, (flipSign σ w : ℝ) * T w = T w) ∧
    ∀ i j, zeroes W (T ∘ insert i j)

variable {W : TestRows I m r} {σ : I → ℚ} {T : Tensor (m+2) I}

theorem screen.even (u : screen W σ T) : Even (complexSigns σ) (moment T) :=
  Constraints.even (G := ∅) ⟨u.1,u.2.1,by simp⟩

theorem screen.kills (u : screen W σ T) (d : Fin r) (q : RingOf I) :
    moment T (q * rowPoly (W d)) = 0 := by
  induction q using word_induct with
  | hw b z =>
    rw [rowPoly,Finset.mul_sum,map_sum]
    simp only [mul_smul_comm,map_smul,smul_eq_mul]
    by_cases e : b = 2
    · subst b
      have g (v : Tuple m I) : word z * word v = word (insert (z 0) (z 1) v) := by
        rw [insert,word_cons,word_cons,word_succ,word_succ,word_zero,mul_one,mul_assoc]
        rfl
      simp only [g,u.1.read]
      have h := congrArg Complex.ofReal (u.2.2 (z 0) (z 1) d)
      simpa [act] using h
    have bnd (n : ℕ) (z : Tuple n I) (v : Tuple m I) :
        ∃ a : Tuple (n+m) I, word z * word v = word a := by
      induction n with
      | zero => rw [Nat.zero_add,word_zero,one_mul]; exact ⟨_,rfl⟩
      | succ n ih =>
        obtain ⟨a,ha⟩ := ih (Fin.tail z)
        rw [Nat.succ_add]
        exact ⟨Fin.cons (z 0) a,by rw [word_succ,word_cons,mul_assoc,ha]⟩
    apply Finset.sum_eq_zero
    intro w _
    obtain ⟨a,ha⟩ := bnd b z w
    rw [ha,moment_grade _ (show b+m ≠ m+2 by omega),mul_zero]
  | hs c q ih => rw [smul_mul_assoc,map_smul,ih,smul_zero]
  | ha q g ih j => rw [add_mul,map_add,ih,j,add_zero]

variable {A : FieldOp I} {v : Law} {y : ℝ → Tensor (m+2) I} [Nonempty I]

def quiet (W : TestRows I m r) (σ : I → ℚ) (A : FieldOp I) (v : Law)
    (y : ℝ → Tensor (m+2) I) :=
  Motion (tensor A (m+2)) v y ∧ ∀ t : ℝ, 0 ≤ t → screen W σ (y t)

theorem quiet.live (ha : Pencil A) (hv : Control v) (q : quiet W σ A v y) :
    Live (ideal W (Pencil.evolve A v)) (m+2) (moment (y 0)) := by
  refine ⟨moment_grade _,Kills.of_generators ?_⟩
  rintro _ ⟨t,ht,_,⟨d,rfl⟩,rfl⟩ p
  obtain ⟨B,hb,_⟩ := ha.invertible hv ht
  have a := transition ha hv q.1 ht
  have b := q.2 t ht
  rw [a] at b
  rw [← invert_change hb p,← map_mul,transport _ _ (q.2 _ le_rfl).1 b.1]
  exact b.kills _ _


theorem quiet.point (ha : Pencil A) (hv : Control v) (q : quiet W σ A v y) (hy : y 0 ≠ 0)
    (g : Good (ideal W (Pencil.evolve A v)) h (complexSigns σ) m)
    (hf : complexSigns σ h = 1) (hs : ∀ i, complexSigns σ i * complexSigns σ i = 1) :
    ∃ u : I → ℂ, u h = 1 ∧ ∀ t, 0 ≤ t →
      zeroC W (pureVec m (translate (Pencil.evolve A v t) u)) := by
  have a := q.2 0 le_rfl
  obtain ⟨M,u,b,p,z⟩ := g.pure hf hs (q.live ha hv) a.even (fun e => hy (a.1.detect e))
  have e := DFunLike.congr_fun (p h) (X h ^ m)
  rw [LinearMap.smul_apply,smul_eq_mul,slice_apply,← pow_succ'] at e
  refine ⟨u,mul_right_cancel₀ z (e.symm.trans (one_mul _).symm),fun _ ht => ?_⟩
  exact evaluate (p.cut h) (by rw [slice_apply,← pow_succ']; exact z) (b.cut h).kill ht

theorem quiet.spans (ha : Pencil A) (hv : Control v) (q : quiet W σ A v y) (hy : y 0 ≠ 0)
    (g : Good (ideal W (Pencil.evolve A v)) h (complexSigns σ) m)
    (hf : complexSigns σ h = 1) {w : ℝ → Tensor (m+2) I} (q' : quiet W σ A v w) :
    ∃ c : ℝ, ∀ t, 0 ≤ t → w t = c • y t := by
  have a := q.2 0 le_rfl
  have b := q'.2 0 le_rfl
  obtain ⟨c,hc⟩ := ((g.next hf).next hf).prop (q'.live ha hv) b.even (q.live ha hv)
    a.even (fun e => hy (a.1.detect e))
  have e : w 0 = c.re • y 0 := by
    funext z
    have d := DFunLike.congr_fun hc (word z)
    rw [b.1.read,LinearMap.smul_apply,smul_eq_mul,a.1.read] at d
    simpa using congrArg Complex.re d
  have l := tensor_aff ha (m+2)
  refine ⟨c.re,fun t ht => ?_⟩
  exact (l.unique hv q'.1 ht).trans (by rw [e,← l.unique hv (q.1.scale l _) ht])

omit [Nonempty I] in
theorem screen_average {x y : Vec I} (hx : zeroes W (power m x)) (hy : zeroes W (power m y))
    (he : Flip σ x y) (hs : ∀ i, complexSigns σ i * complexSigns σ i = 1) :
    screen W σ (pairAvg (m+2) x y) := by
  have u : Constraints ∅ σ (pairAvg (m+2) x y) :=
    average_rows (by simp [Ray]) (by simp [Ray]) he hs _
  refine ⟨u.1,u.2.1,fun i j d => ?_⟩
  have a : pairAvg (m+2) x y ∘ insert i j =
      (2:ℝ)⁻¹ • ((x i * x j) • power m x + (y i * y j) • power m y) := by
    funext w
    simp [pairAvg,insert,power_cons,mul_assoc,mul_add]
  rw [a,(form _).scale,(form _).plus,(form _).scale,(form _).scale,hx d,hy d]
  ring

end SwitchingUES.Supplement.Lift
