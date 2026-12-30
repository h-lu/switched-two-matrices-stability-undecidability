module

public import SwitchingSupplement.Proof.Design

/-! Independent cosine readouts on each interval of activity. The identity theorem applies on a local almost-everywhere filter. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves
open Complex (I)

def tone (a : ℝ) (j : ℕ) :=
  mono (j:ℤ) (Complex.exp (freq j * a) / 2) +
    mono (-(j:ℤ)) (Complex.exp (freq (-(j:ℤ)) * a) / 2)

theorem tone_eval (a t : ℝ) (j : ℕ) :
    ev t (tone a j) = (Real.cos (j * (a+t)):ℂ) := by
  rw [tone,map_add,ev_mono,ev_mono,Complex.ofReal_cos,Complex.cos]
  simp only [freq,Int.cast_neg,Int.cast_natCast,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_add,div_mul_eq_mul_div,← Complex.exp_add,← add_div]
  congr 3 <;> ring

theorem tone_coeff (a : ℝ) {j k : ℕ} (hk : 0 < k) :
    (tone a j).coeff k = if j = k then Complex.exp (freq j * a)/2 else 0 := by
  have h : -(j:ℤ) ≠ (k:ℤ) := by omega
  simp [tone,h]

theorem independent_cos {p : ℕ} {a t : ℝ} (f : Fin p → ℕ)
    (u : Function.Injective f) (hp : ∀ i, 0 < f i) (w : Fin p → ℝ)
    (h : ∀ᶠ r in near t, ∑ i, w i * Real.cos (f i * (a+r)) = 0) : ∀ i, w i = 0 := by
  have e : ∑ i, (w i:ℂ) • tone a (f i) = (0:Series) := by
    apply series_eq (t := t)
    filter_upwards [h] with r hr
    simp only [map_sum,ev_smul,tone_eval,map_zero]
    exact_mod_cast hr
  intro i
  have z := congrArg (fun b : Series => b.coeff (f i)) e
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul,tone_coeff _ (hp i),
    u.eq_iff,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at z
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (div_ne_zero (Complex.exp_ne_zero _) (by norm_num)))

theorem sin_present (a t : ℝ) : ¬ ∀ᶠ r in near t, Real.sin (a+r) = 0 := by
  intro h
  have e : (angle a).osc true = 0 := by
    apply series_eq (t := t)
    filter_upwards [h] with r hr
    change (angle a).move r true = _
    rw [Phase.move_angle,Phase.angle_s,hr,Complex.ofReal_zero,map_zero]
  have b := congrFun (Phase.move_angle a (Real.pi/2-a)) true
  simp [Phase.move,e] at b

variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {v : Law}
  {x : PathP n} {z : Trace} {a s : ℝ}

theorem present (h : B.Record E v a x z s) (hs : B.Small)
    {d : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → Real.sin (a+t) ≠ 0 → 0 < d t) :
    ¬ ∀ᵐ t ∂time, v t * d t = 0 := by
  obtain ⟨t,ht,b⟩ := h.active hs
  intro e
  apply sin_present a t
  filter_upwards [b,near_time ht e,near_time ht ae_time_ge] with r hr er hr'
  by_contra ne
  exact mul_ne_zero (left_ne_zero_of_mul hr.1) (hd _ hr' ne).ne' er

end SwitchingUES.Supplement.Lift
