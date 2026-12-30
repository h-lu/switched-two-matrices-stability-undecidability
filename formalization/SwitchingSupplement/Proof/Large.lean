module

public import SwitchingSupplement.Proof.LieLimit

/-! A common finite rational rotation scale across the entire cube, with the first control matrix fixed. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

theorem spin_apply (t : Z O → ℝ) (x : Vec (Full I O)) (i : Full I O) :
    (spin I t).mulVec x i =
      Sum.elim (fun _ => (0:ℝ)) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
        (fun z => if z.2 then -(t z.1*x (f z.1)) else t z.1*x (g z.1)))) i := by
  simp only [spin,Matrix.sum_mulVec,Matrix.smul_mulVec,wedge,Finset.sum_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rcases i with _|_|_|⟨j,_|_⟩
  · simp [f,g,plane,pin]
  · simp [f,g,plane,pin]
  · simp [f,g,plane,pin]
  · simp [f,g,plane,pin,mul_ite,-Fintype.sum_sum_type]
  simp [f,g,plane,pin,mul_ite,-Fintype.sum_sum_type,Finset.sum_neg_distrib]

def times (t : Z O → ℚ) (m : ℕ) (j : Z O) := m * t j

theorem rotate_eq (t : Z O → ℚ) (m : ℕ) (S : Body I O) (k i : Full I O) :
    damped S (times t m) (1/2) (pin k) i = damped S 0 (1/2) (pin k) i +
      (m:ℝ) * spin I (fun j => (t j:ℝ)) i k := by
  have e := spin_apply (fun j => (t j:ℝ)) (pin k) i
  simp only [col] at e
  rw [e]
  rcases i with _|_|_|⟨j,_|_⟩
  all_goals simp [damped,rotor,times]
  all_goals ring

variable {p n : ℕ} {U : Point p → Body I O} (e : Full I O ≃ Fin n)

theorem second_cont (a : Pattern U) :
    Continuous (fun s => matrix e (damped (U s) 0) (1/2)) := by
  apply continuous_matrix
  intro i j
  obtain ⟨z,h⟩ := ((a.tag 0 (e.symm i)).entries (e.symm j)).2
  have eq : (fun s => matrix e (damped (U s) 0) (1/2) i j) = z.eval :=
    funext fun s => (h s).symm
  rw [eq]
  unfold Aff.eval
  fun_prop

theorem chosen [NeZero n] (a : Pattern U) {w : Vec I} {u : Vec O} (b : (U 0).Balanced w u)
    {P : Prop} (c : (U 0).Circuit P) (t : Z O → ℚ) (h : Tunes fun j => (t j:ℝ)) :
    ∃ m : ℕ, ∀ s ∈ cube p, Generates (family e (fun r => damped (U r) (times t m)) s) := by
  have g := limit e (plain_skew a b) (observed a b c) h
  obtain ⟨m,r⟩ := LieTest.large (second_cont e a) g
  refine ⟨m,fun s hs => ?_⟩
  convert r s hs using 1
  funext i
  ext j k
  fin_cases i
  · obtain ⟨q,hq⟩ := ((a.tag (times t m) (e.symm j)).entries (e.symm k)).1
    exact (hq s).symm.trans ((hq 0).trans (base_eq a b _ (e.symm j) (e.symm k)).symm)
  exact rotate_eq t m (U s) (e.symm k) (e.symm j)

end SwitchingUES.Supplement.Tag
