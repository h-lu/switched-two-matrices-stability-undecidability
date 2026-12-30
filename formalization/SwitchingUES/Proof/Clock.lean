module

public import SwitchingUES.Proof.Phase

/-! Recovering a real angle and avoiding the isolated contacts of one or two clocks. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Complex (I)
namespace Phase

variable {p q : Phase} {t : ℝ}

@[simp] theorem chi_angle (t : ℝ) : (angle t).chi = Complex.exp (t * I) := by
  simp [chi,Complex.exp_mul_I]

def star (p : Phase) : Phase := fun i => conj (p i)

@[simp] theorem chi_star (p : Phase) : p.star.chi = conj p.psi := by
  simp [star,chi,psi]

theorem circle.star (h : p.circle) : circle (Phase.star p) := by
  unfold Phase.star circle
  simpa using congrArg conj (show p false ^ 2 + p true ^ 2 = 1 from h)

theorem circle.angle (h : circle p) (e : p.star.chi = p.chi ∨ p.star.chi = -p.chi) :
    ∃ a : ℝ, p = Waves.angle a := by
  have b := h.inv
  rw [chi_star] at e
  have u : conj p.chi = p.psi ∨ conj p.chi = -p.psi := by
    rcases e with e | e
    · left; rw [← e]; simp
    right
    rw [← neg_eq_iff_eq_neg.mpr e]; simp
  have n := Complex.normSq_nonneg p.chi
  have v : Complex.normSq p.chi = 1 := by
    rcases u with u | u
    · apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self,u,mul_comm,b,Complex.ofReal_one]
    have e : Complex.normSq p.chi = -1 := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self,u,neg_mul,mul_comm,b]
      simp
    linarith
  rw [Complex.normSq_eq_norm_sq] at v
  have a : ‖p.chi‖ = 1 := by nlinarith [norm_nonneg p.chi]
  refine ⟨p.chi.arg,h.eq_chi (circle_angle _) ?_⟩
  have e := Complex.norm_mul_exp_arg_mul_I p.chi
  rw [a,Complex.ofReal_one,one_mul] at e
  rw [chi_angle,e]

theorem move_neg (p : Phase) (t : ℝ) : (-p).move t = -(p.move t) := by
  funext b; cases b <;> simp [move_c,move_s] <;> ring

theorem move_scale (p : Phase) (t : ℝ) (a : ℂ) : (a • p).move t = a • p.move t := by
  funext b; cases b <;> simp [move_c,move_s] <;> ring

theorem move_vel (p : Phase) (t : ℝ) : p.vel.move t = (p.move t).vel := by
  funext b; cases b <;> simp [move_c,move_s] <;> ring

theorem osc_circle (h : p.circle) : p.osc false ^ 2 + p.osc true ^ 2 = 1 := by
  apply series_eq (t := 0)
  refine Eventually.of_forall fun r => ?_
  rw [map_add,map_pow,map_pow,map_one]
  exact h.move r

theorem cont (p : Phase) (b : Bool) : Continuous (fun r => p.move r b) :=
  cont_ev _

theorem circle.regular (h : p.circle) {P : ℝ → Prop} (e : ∀ᶠ r in 𝓝 t, P r) :
    ∃ r, P r ∧ p.move r true ≠ 0 := by
  by_contra! hn
  have hd : HasDerivAt (fun _ => (0:ℂ)) (p.move t false) t :=
    (p.der t true).congr_of_eventuallyEq (e.mono fun r he => (hn r he).symm)
  have u := hd.unique (hasDerivAt_const _ _)
  have b := h.move t
  unfold circle at b
  rw [u,hn _ e.self_of_nhds] at b
  norm_num at b

theorem circle.both (h : p.circle) (k : q.circle) :
    ∃ r : ℝ, 0 < r ∧ p.move r true ≠ 0 ∧ q.move r true ≠ 0 := by
  obtain ⟨t,ht,hp⟩ := h.regular (lt_mem_nhds (show (0:ℝ) < 1 from one_pos))
  obtain ⟨r,⟨hr,hu⟩,hv⟩ := k.regular ((lt_mem_nhds ht).and
    ((p.cont true).continuousAt.eventually_ne hp))
  exact ⟨r,hr,hu,hv⟩

end Phase
end SwitchingUES.Waves
