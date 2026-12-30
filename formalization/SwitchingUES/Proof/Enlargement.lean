module

public import SwitchingUES.Proof.Boundary

/-! Cover the data columns by a larger homogeneous list whose two extremal degrees include the orientation and the marker. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


open Polynomial

theorem span_datum (hp : p.circle) (u : Endpoints k → ℂ) :
    ∃ v : Fin (n+2*k+1) → ℂ,
      combine u (datum n (p.osc false) (p.osc true)) =
        ∑ j, v j • wave p (lower (n := n) (k := k) (some j)) := by
  let f := lowPoly n u
  refine ⟨fun i => f.coeff i.val,?_⟩
  have e := f.as_sum_range_C_mul_X_pow' (show f.natDegree < n+2*k+1 from
    Nat.lt_succ_of_le (low_degree _ _))
  rw [← Fin.sum_univ_eq_sum_range] at e
  rw [datum_poly (Phase.osc_circle hp),show lowPoly n u = _ from e,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lower,Option.elim,map_mul,map_pow,wave_X,aeval_C,aeval_X,
    ← LaurentPolynomial.C_eq_algebraMap,LaurentPolynomial.smul_eq_C_mul]
  rw [mul_left_comm]

theorem span_raw (hp : p.circle) (x : Slot k → ℂ) :
    ∃ v : Lower n k → ℂ, combine x (clockRow n p) = combine v (wave p ∘ lower) := by
  obtain ⟨v,hv⟩ := span_datum (n := n) hp (x ∘ some)
  refine ⟨fun i => i.elim (x none) v,?_⟩
  rw [combine,Fintype.sum_option,combine,Fintype.sum_option]
  simp only [Option.elim,Function.comp_apply,lower,map_pow,wave_X] at *
  exact congrArg ((x none • (p.osc true)^(2*n+1)) + ·) hv

theorem low_eval (p : Phase) (x : Lower n k → ℂ) :
    (B.low p).mulVec x = B.U.state (jets 0 (combine x (wave p ∘ lower))) := by
  rw [jets_combine,map_sum]
  funext a
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [low,Matrix.of_apply,Bank.at_start,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem cover (hp : p.circle) (x : Slot k → ℂ) :
    ∃ v, (B.M p).mulVec x = (B.low p).mulVec v := by
  obtain ⟨v,e⟩ := span_raw (n := n) hp (fun i => x i * (B.S.weight i:ℂ))
  refine ⟨v,?_⟩
  have h := B.M_move p 0 x
  rw [Phase.start] at h
  rw [h,B.low_eval,← e]
  simp only [combine,Gain.column,mul_smul]

def bottom := B.U.stateAt (MvPolynomial.C B.S.eps) 0
def coefficient : ℂ := ((B.S.eps * B.S.eta : ℚ):ℂ)

theorem coeff_ne : B.coefficient ≠ 0 := by
  unfold coefficient; exact_mod_cast (mul_pos B.S.he B.S.hb).ne'

theorem init (p : Phase) :
    B.G p = B.bottom + B.coefficient • B.waveTop p := by
  rw [G,bottom,coefficient,waveTop,Bank.at_start,Bank.at_start,Bank.at_start,Gain.wave_guide,
    wave_C,wave_marker,Gain.guide,jets_add,jets_smul,map_add,map_smul]

theorem cover_low (hp : p.circle) (x : Slot k → ℂ) :
    ∃ u, B.position p x - B.bottom - B.coefficient • B.waveTop p = (B.low p).mulVec u := by
  obtain ⟨u,hu⟩ := B.cover hp x
  refine ⟨u,?_⟩
  rw [position,init,hu]; abel

theorem cover_high (hp : p.circle) (x : Slot k → ℂ) :
    ∃ u, B.position p x - B.bottom = (B.high p).mulVec u := by
  obtain ⟨u,hu⟩ := B.cover_low hp x
  exact ⟨fun i => i.elim B.coefficient u, by rw [split_high]; exact sub_eq_iff_eq_add'.mp hu⟩

end Setup
end SwitchingUES.Waves
