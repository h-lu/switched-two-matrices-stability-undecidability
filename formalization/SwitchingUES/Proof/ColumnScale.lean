module

public import SwitchingUES.Proof.FiniteTests

/-! Scaling column spans independently according to their homogeneous degrees. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


theorem scale_top (s : ℂ) (p : Phase) :
    B.waveTop (s • p) = s ^ bandSize n • B.waveTop p :=
  funext fun i => B.high_scale p s i none

theorem scale_low (s : ℂ) (p : Phase) (i : Ax n) (j : Lower n k) :
    B.low (s • p) i j = s ^ degree (some j) * B.low p i j :=
  B.high_scale p s i (some j)

theorem span_scaled {J : Type} [Fintype J] {M N : Matrix (Ax n) J ℂ}
    {w : J → ℂ} {u : Ax n → ℂ} (hw : ∀ j, w j ≠ 0)
    (h : ∀ i j, M i j = w j * N i j) :
    (∃ c, u = M.mulVec c) ↔ (∃ c, u = N.mulVec c) := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨fun j => w j * c j,funext fun i => ?_⟩
    exact Finset.sum_congr rfl fun j _ => by simp only [h]; ring
  · rintro ⟨c,rfl⟩
    refine ⟨fun j => (w j)⁻¹ * c j,funext fun i => ?_⟩
    exact Finset.sum_congr rfl fun j _ => by simp only [h]; have := hw j; field_simp

theorem high_same {s : ℂ} (hs : s ≠ 0) (p : Phase) (u : Ax n → ℂ) :
    (∃ c, u = (B.high (s • p)).mulVec c) ↔ (∃ c, u = (B.high p).mulVec c) :=
  span_scaled (w := fun j => s ^ degree j) (fun _ => pow_ne_zero _ hs) (B.high_scale p s)

theorem low_same {s : ℂ} (hs : s ≠ 0) (p : Phase) (u : Ax n → ℂ) :
    (∃ c, u = (B.low (s • p)).mulVec c) ↔ (∃ c, u = (B.low p).mulVec c) :=
  span_scaled (w := fun j => s ^ degree (some j)) (fun _ => pow_ne_zero _ hs) (B.scale_low s p)

theorem high_sample {s : ℂ} (hs : s ≠ 0) (r : ℂ) (hp : p.circle) (a : Slot k → ℂ) :
    ∃ c, r • B.position p a - r • B.bottom = (B.high (s • p)).mulVec c := by
  obtain ⟨c,hc⟩ := B.cover_high hp a
  exact (B.high_same hs _ _).mpr ⟨r • c,by rw [Matrix.mulVec_smul,← hc,smul_sub]⟩

theorem low_sample {s : ℂ} (hs : s ≠ 0) (r : ℂ) (hp : p.circle) (a : Slot k → ℂ) :
    ∃ c, s ^ bandSize n • (r • B.position p a - r • B.bottom) -
      (r*B.coefficient) • B.waveTop (s • p) = (B.low (s • p)).mulVec c := by
  obtain ⟨c,hc⟩ := B.cover_low hp a
  refine (B.low_same hs _ _).mpr ⟨s ^ bandSize n • r • c,?_⟩
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,← hc,B.scale_top,smul_sub r,smul_sub r,
    smul_sub _ (_ - _),smul_comm (r*B.coefficient) _ (B.waveTop p),mul_smul]

end Setup

variable {p : Phase}

theorem Phase.axis.scale (h : p.axis) {s : ℂ} (hs : s ≠ 0) : (s • p).axis := by
  refine ⟨smul_ne_zero hs h.1,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_add,h.2,mul_zero]

theorem Phase.axis.move (h : p.axis) (t : ℝ) : (p.move t).axis := by
  obtain ⟨d,_,e⟩ := h.dir
  have u : p.move t = Complex.exp (freq d * t) • p := by
    funext b
    rw [Phase.move,(e b).2,ev_mono,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [u]
  exact h.scale (Complex.exp_ne_zero _)

end SwitchingUES.Waves
