module

public import SwitchingSupplement.Proof.Index

/-! Sturm–Tarski query formula over distinct roots, including multiple-root inputs. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial

theorem jump_query {f : UP} {x : ℝ} (h : x ∈ roots f) (g : UP) :
    jump f (f.derivative * g) x = 2 * sg (g.eval x) := by
  have hf : f ≠ 0 := by intro e; simp [e,roots] at h
  have hx : f.IsRoot x := (roots_spec hf).mp h
  by_cases hz : g.eval x = 0
  · rw [hz,sg_zero,mul_zero]
    by_cases he : f.derivative * g = 0
    · simp [he,jump]
    have a : 0 < g.rootMultiplicity x := (rootMultiplicity_pos (right_ne_zero_of_mul he)).mpr hz
    have u : ¬ (f.derivative*g).rootMultiplicity x < f.rootMultiplicity x := by
      rw [rootMultiplicity_mul he,derivative_rootMultiplicity_of_root hx]
      omega
    simp [jump,u]
  obtain ⟨q,hq,hq'⟩ := factor f x hf
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hf).mpr hx).ne'
  rw [hk] at hq
  let b := (C (↑(k+1:ℕ) : ℝ) * q + (X-C x)*q.derivative)*g
  have eb : b.eval x = (↑(k+1:ℕ):ℝ) * q.eval x * g.eval x := by simp [b]
  have hb : b.eval x ≠ 0 := by rw [eb]; positivity
  have e : f.derivative*g = (X-C x)^k * b := by
    rw [hq,derivative_mul,derivative_pow,derivative_X_sub_C,Nat.succ_sub_one,pow_succ]
    unfold b
    ring
  rw [jump,e,mult_factor hb,hk,ite_eq_left (Nat.lt_succ_self k),delta,east_mul,west_mul,
    hq,east_factor hq',west_factor hq',east_factor hb,west_factor hb,eb,sg_mul,
    sg_mul,sg_pos (by positivity : 0 < (↑(k+1:ℕ):ℝ)),one_mul,pow_succ]
  have a : (-1:ℚ)^k * (-1:ℚ)^k = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  linear_combination (sg (g.eval x) * (1 + (-1:ℚ)^k * (-1:ℚ)^k)) * sg_sq hq' +
    sg (g.eval x) * a

theorem query (f g : UP) :
    index f (f.derivative * g) / 2 = ∑ x ∈ roots f, sg (g.eval x) := by
  rw [div_eq_iff (by norm_num : (2:ℚ) ≠ 0),mul_comm _ (2:ℚ),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hx => jump_query hx g

end SwitchingUES.Supplement.QE
