module

public import SwitchingSupplement.Proof.Damping

/-! The hub couplings are small enough for strictly positive loss on the damped coordinates, even for unequal group weights. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


open Pencils Dynamics
open scoped Classical
variable {I O : Type} [Fintype I] [Fintype O]

variable {S : Body I O} {ω : Z O → ℚ} {w : Vec I} {u : Vec O}

theorem lower {m σ : ℝ} (a b h : ℝ) (ha : m ∈ Icc (1/2:ℝ) 1) (hp : 0 < σ) (hs : σ ≤ 1) :
    a^2/4 + b^2/4 + σ*h^2/2 ≤ σ*h^2 + (m * (a^2+b^2) + σ*(1-m)*a*h) := by
  have c : 0 ≤ σ*(1-m) := mul_nonneg hp.le (sub_nonneg.mpr ha.2)
  have d : σ*(1-m) ≤ 1/2 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr ha.2) hs).trans (by linarith [ha.1])
  have e : σ*(1-m) ≤ σ := mul_le_of_le_one_right hp.le (by linarith [ha.1])
  have t := mul_nonneg c (sq_nonneg (a+h))
  linarith [mul_le_mul_of_nonneg_right d (sq_nonneg a),
    mul_le_mul_of_nonneg_right e (sq_nonneg h),
    mul_le_mul_of_nonneg_right ha.1 (add_nonneg (sq_nonneg a) (sq_nonneg b)),sq_nonneg b]

omit [Fintype I] in
theorem spread (u : Vec O) (x : Vec (Full I O)) :
    loss u x = ∑ j, ((σ O:ℝ)*x hub^2 + (mass u j * ((x (f j))^2 + (x (g j))^2) +
      (σ O:ℝ)*(1-mass u j)*x (f j)*x hub)) := by
  have h : 0 < Fintype.card (Z O) := Fintype.card_pos_iff.mpr ⟨blank⟩
  conv_rhs => rw [Finset.sum_add_distrib]
  rw [loss,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,σ,
    Rat.cast_inv,Rat.cast_natCast,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

omit [Fintype I] in
theorem loss_spec (a : ∀ j, u j ∈ Icc (1/2:ℝ) 1) (x : Vec (Full I O)) :
    0 ≤ loss u x ∧ (loss u x = 0 ↔ off x) := by
  let q (j : Z O) := (σ O:ℝ)*x hub^2 + (mass u j * ((x (f j))^2 + (x (g j))^2) +
      (σ O:ℝ)*(1-mass u j)*x (f j)*x hub)
  have bd (j) := lower (x (f j)) (x (g j)) (x hub) (mass_range a j) (pos O) (small O)
  have p := pos O
  have n (j) : 0 ≤ q j := le_trans (by positivity) (bd j)
  rw [spread]
  refine ⟨Finset.sum_nonneg fun j _ => n j,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => n j)]
  constructor
  · intro h
    have e (j) := (bd j).trans_eq (h j (Finset.mem_univ _))
    have c := mul_nonneg p.le (sq_nonneg (x hub))
    refine ⟨?_,fun j => ?_,fun j => ?_⟩
    · by_contra b
      linarith [e blank,sq_nonneg (x (f blank)),sq_nonneg (x (g blank)),
        mul_pos p (sq_pos_of_ne_zero b)]
    · nlinarith [e j,sq_nonneg (x (g j))]
    nlinarith [e j,sq_nonneg (x (f j))]
  intro h j _
  simp [q,h.1,h.2.1,h.2.2]

theorem reverse_row (a : S.Balanced w u) (v : ℝ) (x : Vec (Full I O)) :
    (∑ i, w i * x (orig i) * pull S v x i) =
      ∑ o, u o * S.C v o (x ∘ orig) * x (g (site o)) := by
  simp only [pull,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [a.basis,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases b : w i = u o
  · rw [b,Function.comp_apply]; ring
  rw [a.support _ _ _ b]
  ring

theorem charge (a : S.Balanced w u) (v : ℝ) (x : Vec (Full I O)) :
    (∑ i, w i * x (orig i) * damped S ω v x (orig i)) +
      x aux * damped S ω v x aux = -(∑ j, mass u j * row S v j x * x (g j)) := by
  change (∑ i, w i * x (orig i) * (S.K v (x ∘ orig) i - pull S v x i)) +
    x aux * (-x (g anchor)) = _
  simp only [mul_sub,Finset.sum_sub_distrib,reverse_row a]
  rw [show (∑ i, w i * x (orig i) * S.K v (x ∘ orig) i) = 0 from a.skew _ _]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,row,mass,Sum.elim_inl,Sum.elim_inr,anchor,site]
  ring

omit [Fintype I] in
theorem rotor_charge (v : ℝ) (x : Vec (Full I O)) (j : Z O) :
    ∑ b, mass u j * x (plane j b) * damped S ω v x (plane j b) =
    mass u j * row S v j x * x (g j) + (σ O:ℝ) * x hub * x (f j) -
    (mass u j * ((x (f j))^2+(x (g j))^2) + (σ O:ℝ)*(1-mass u j)*x (f j)*x hub) := by
  rw [Fintype.sum_bool]
  change mass u j * x (g j) * (row S v j x - x (g j) - (2*v*ω j)*x (f j)) +
    mass u j * x (f j) * ((σ O:ℝ)*x hub - x (f j) + (2*v*ω j)*x (g j)) = _
  ring

theorem energy (a : S.Balanced w u) (v : ℝ) (x : Vec (Full I O)) :
    ∑ i, weight w u i * x i * damped S ω v x i = -loss u x := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  rw [Fintype.sum_prod_type]
  change (∑ i, w i * x (orig i) * damped S ω v x (orig i)) +
    (1 * x aux * damped S ω v x aux + (1 * x hub * (-x hub - (σ O:ℝ)*∑ j, x (f j)) +
      ∑ j, ∑ b, mass u j * x (plane j b) * damped S ω v x (plane j b))) = _
  rw [one_mul,← add_assoc,charge a]
  simp only [rotor_charge,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,loss]
  ring

omit [Fintype I] in
theorem loss_cont : Continuous (loss u : Vec (Full I O) → ℝ) := by
  unfold loss
  fun_prop

end SwitchingUES.Supplement.Tag
