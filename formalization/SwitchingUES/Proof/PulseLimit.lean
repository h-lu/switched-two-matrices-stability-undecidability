module

public import SwitchingUES.Proof.HighBank

/-! Joint limits of the state and force with bounded phase and slot variables. Only the orientation column survives alongside the constant. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Tensors MvPolynomial
variable {n k : ℕ}

def leadPulse (n : ℕ) (p : Phase) (c : Data k) : Series :=
  LaurentPolynomial.C (1/32:ℂ) +
    ((c none:ℂ) * (2*(1/32:ℂ))) • clockRow n p (k := k) none

def leading (n : ℕ) (p : Phase) (c : Data k) : ℂ :=
  1/32 + (c none:ℂ) * (2*(1/32:ℂ)) * p true ^ (2*n+1)

theorem lead_value (n : ℕ) (p : Phase) (c : Data k) :
    jets 0 (leadPulse n p c) 0 = leading n p c := by
  rw [leadPulse,jets_add,jets_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    jets_zero,jets_zero,ev_C]
  have ep : ev 0 (p.osc true) = p true := congrFun (Phase.start _) _
  simp [clockRow,raw,leading,ep]

namespace Limit
variable {A : Type} {f : Filter A} {m : A → ℕ} {p : A → Phase} {q : Phase}
    {c : A → Data k} {d : Data k}

theorem weak (hm : Tendsto m f atTop) :
    Tendsto (fun a => (((gains (m a)).eps * (gains (m a)).eta:ℚ):ℂ)) f (𝓝 0) := by
  have h := (eta hm).const_mul (((1/32:ℚ):ℂ))
  simpa only [Rat.cast_mul,mul_zero,gains] using h

theorem guide (hm : Tendsto m f atTop) (hp : ∀ b, Tendsto (fun a => p a b) f (𝓝 (q b)))
    (n j : ℕ) : Tendsto (fun a => jets 0 ((gains (m a)).guide n (p a)) j)
      f (𝓝 (jets 0 (LaurentPolynomial.C (1/32:ℂ)) j)) := by
  have he := (weak hm).mul (waveJets hp (markerPoly n) j)
  rw [zero_mul] at he
  simp only [Gain.guide,jets_add,jets_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e (m) : ((gains m).eps:ℂ) = 1/32 := by simp [gains]
  simp only [e]
  simpa only [wave_marker,add_zero] using
    he.const_add (jets 0 (LaurentPolynomial.C (1/32:ℂ)) j)

theorem pulse (hm : Tendsto m f atTop) (hp : ∀ b, Tendsto (fun a => p a b) f (𝓝 (q b)))
    (hc : ∀ i, Tendsto (fun a => c a i) f (𝓝 (d i)))
    (n j : ℕ) : Tendsto (fun a => jets 0 ((gains (m a)).pulse n (p a) (cx (c a))) j)
      f (𝓝 (jets 0 (leadPulse n q d) j)) := by
  have e (i : Slot k) := waveJets hp (rawPoly n i) j
  simp only [wave_raw] at e
  have he := ((hc none).ofReal.mul_const (2*(1/32:ℂ))).mul (e none)
  have h (i : Endpoints k) : Tendsto (fun a => weighted (gains (m a)) (cx (c a)) (some i) *
      jets 0 (clockRow n (p a) (some i)) j) f (𝓝 0) := by
    simpa only [weighted,Gain.weight,Option.elim,cx,mul_zero,zero_mul] using
      ((hc (some i)).ofReal.mul (weak hm)).mul (e (some i))
  have u := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simp only [Finset.sum_const_zero] at u
  have ez (m) : ((gains m).weight (k := k) none:ℂ) = 2*(1/32) := by
    simp [Gain.weight,gains]
  simp only [Gain.pulse,sum_columns,leadPulse,jets_add,jets_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,jets_combine,Finset.sum_apply]
  simpa only [weighted,cx,ez,clockRow,raw,Option.elim,add_zero,Function.comp_apply]
    using (guide hm hp n j).add (he.add u)

theorem force (hl : large n k) (hm : Tendsto m f atTop)
    (hp : ∀ b, Tendsto (fun a => p a b) f (𝓝 (q b)))
    (hc : ∀ i, Tendsto (fun a => c a i) f (𝓝 (d i))) :
    Tendsto (fun a => (family hl (m a)).thrust (p a) (cx (c a))) f (𝓝 (leading n q d)) := by
  have e (a) := (family hl (m a)).thrust_move (p a) 0 (cx (c a))
  simp only [Phase.start] at e
  simp only [e,← lead_value]
  exact tune hl hm (pulse hm hp hc n) _ _

theorem pos (hl : large n k) (hm : Tendsto m f atTop)
    (hp : ∀ b, Tendsto (fun a => p a b) f (𝓝 (q b)))
    (hc : ∀ i, Tendsto (fun a => c a i) f (𝓝 (d i))) (i : Ax n) :
    Tendsto (fun a => (family hl (m a)).position (p a) (cx (c a)) i) f (𝓝 0) := by
  have e (a) := (family hl (m a)).pos_move (p a) 0 (cx (c a))
  simp only [Phase.start] at e
  simp only [e]
  exact state hl hm (pulse hm hp hc n) i

end Limit
end SwitchingUES.Waves
