module

public import SwitchingUES.Proof.Harmonics

/-! Real-time absolute continuity of complex coordinates on compact intervals and on the half-line. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open scoped Interval
open Pencils

abbrev Trace := ℝ → ℂ

variable {a b t : ℝ} {x y : Trace} {p : ℂ}

theorem real_der (h : HasDerivAt x p t) : HasDerivAt (fun s => (x s).re) p.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

theorem imag_der (h : HasDerivAt x p t) : HasDerivAt (fun s => (x s).im) p.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h

theorem conj_der (h : HasDerivAt x p t) : HasDerivAt (fun s => conj (x s)) (conj p) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ h

theorem re_ac (h : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t => (x t).re) a b :=
  Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem im_ac (h : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t => (x t).im) a b :=
  Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem combine_ac (h : AbsolutelyContinuousOnInterval (fun t => (x t).re) a b)
    (k : AbsolutelyContinuousOnInterval (fun t => (x t).im) a b) :
    AbsolutelyContinuousOnInterval x a b := by
  let M := Complex.I • Complex.ofRealCLM
  have e : x = Complex.ofRealCLM ∘ (fun t => (x t).re) + M ∘ (fun t => (x t).im) := by
    funext r
    simp [M,mul_comm Complex.I]
  rw [e]
  exact (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval h).add
    (M.lipschitzWith.comp_absolutelyContinuousOnInterval k)

theorem cmul_ac (h : AbsolutelyContinuousOnInterval x a b)
    (k : AbsolutelyContinuousOnInterval y a b) :
    AbsolutelyContinuousOnInterval (fun t => x t * y t) a b := by
  apply combine_ac
  · simp only [Complex.mul_re]
    exact ((re_ac h).mul (re_ac k)).sub ((im_ac h).mul (im_ac k))
  · simp only [Complex.mul_im]
    exact ((re_ac h).mul (im_ac k)).add ((im_ac h).mul (re_ac k))

def CReg (x : Trace) := ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval x 0 T

namespace CReg
theorem const (p : ℂ) : CReg (fun _ => p) := fun _ _ => const_ac _ _ _

theorem re (h : CReg x) : AC (fun t => (x t).re) := fun _ ht => re_ac (h _ ht)
theorem im (h : CReg x) : AC (fun t => (x t).im) := fun _ ht => im_ac (h _ ht)
theorem star (h : CReg x) : CReg (fun t => conj (x t)) :=
  fun _ ht => Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval (h _ ht)

theorem add (h : CReg x) (k : CReg y) : CReg (fun t => x t + y t) :=
  fun _ ht => (h _ ht).add (k _ ht)
theorem sub (h : CReg x) (k : CReg y) : CReg (fun t => x t - y t) :=
  fun _ ht => (h _ ht).sub (k _ ht)
theorem mul (h : CReg x) (k : CReg y) : CReg (fun t => x t * y t) :=
  fun _ ht => cmul_ac (h _ ht) (k _ ht)
theorem scale (h : CReg x) (p : ℂ) : CReg (fun t => p * x t) := (const p).mul h

theorem sum {J : Type} (s : Finset J) (f : J → Trace) (h : ∀ j, CReg (f j)) :
    CReg (fun t => ∑ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

theorem at_pos (h : CReg x) (ht : 0 < t) : ContinuousAt x t :=
  (h (t+1) (by linarith)).continuousOn.continuousAt (by
    rw [uIcc_of_le (by linarith : 0 ≤ t+1)]
    exact Icc_mem_nhds ht (by linarith))

theorem fixed (h : CReg x) (e : ∀ᵐ r ∂time, HasDerivAt x 0 r) (ht : 0 ≤ t) : x t = x 0 := by
  obtain ⟨c,hc⟩ := (h t ht).const_of_ae_hasDerivAt_zero (by
    filter_upwards [ae_time.mp e] with r hr
    rw [uIcc_of_le ht]
    exact fun hp => hr hp.1)
  exact (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm

end CReg
end SwitchingUES.Waves
