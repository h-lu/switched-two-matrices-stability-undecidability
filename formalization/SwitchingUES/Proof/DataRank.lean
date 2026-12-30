module

public import SwitchingUES.Proof.DataColumns

/-! Independence of the data and orientation jets at every finite complex noncontact phase. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Polynomial

variable {n k : ℕ} {c w : Series} {p : Phase} {t : ℝ}

def curve (n : ℕ) (i : Endpoints k) : Polynomial ℂ :=
  if i.1 then -((1-X)^n * (1-X^2)^i.2.val) else (1+X)^n * (1-X^2)^i.2.val

def lowPoly (n : ℕ) (x : Endpoints k → ℂ) :=
  ∑ i, C (x i) * curve n i

theorem low_degree (n : ℕ) (x : Endpoints k → ℂ) :
    (lowPoly n x).natDegree ≤ n + 2*k := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply le_trans (natDegree_C_mul_le _ _)
  have h₂ : ((1-X^2 : Polynomial ℂ)).natDegree ≤ 2 := by
    apply le_trans (natDegree_sub_le _ _); simp
  have a : ((1+X : Polynomial ℂ)).natDegree ≤ 1 := by
    apply le_trans (natDegree_add_le _ _); simp
  have b : ((1-X : Polynomial ℂ)).natDegree ≤ 1 := by
    apply le_trans (natDegree_sub_le _ _); simp
  rcases i with ⟨d,j⟩
  have e := j.isLt
  cases d <;> simp only [curve,ite_true,Bool.false_eq_true,ite_false,natDegree_neg] <;>
    apply le_trans natDegree_mul_le <;> rw [natDegree_pow,natDegree_pow] <;>
    have hu : j.val * (1-X^2 : Polynomial ℂ).natDegree ≤ k*2 := by gcongr
  · have := Nat.mul_le_mul_left n a
    omega
  · have := Nat.mul_le_mul_left n b
    omega

theorem datum_curve (h : c^2+w^2=1) (n : ℕ) (i : Endpoints k) :
    datum n c w i = w * aeval c (curve n i) := by
  have hw : 1-c^2 = w^2 := by linear_combination -h
  rcases i with ⟨d,j⟩
  cases d
  · simp only [datum,Bool.false_eq_true,ite_false,curve,branch,map_mul,map_pow,
      map_add,map_sub,map_one,aeval_X,hw,pow_succ w (2*j.val),pow_mul]
    ring
  · simp only [datum,ite_true,curve,branch,map_neg,map_mul,map_pow,map_sub,map_one,
      aeval_X,hw,Odd.neg_pow (show Odd (2*j.val+1) from ⟨_,rfl⟩),pow_succ w (2*j.val),pow_mul]
    ring

theorem datum_poly (h : c^2+w^2=1) (n : ℕ) (x : Endpoints k → ℂ) :
    combine x (datum n c w) = w * aeval c (lowPoly n x) := by
  rw [combine,lowPoly,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [datum_curve h,map_mul,aeval_C,← LaurentPolynomial.C_eq_algebraMap,
    LaurentPolynomial.smul_eq_C_mul,mul_left_comm]

theorem data_full (hl : large n k) (x : Endpoints k → ℂ) (he : lowPoly n x = 0) :
    x = 0 := by
  have hz (p : Phase) (hp : p.circle) : combine x (datum n (p.osc false) (p.osc true)) = 0 :=
    by rw [datum_poly (Phase.osc_circle hp),he,map_zero,mul_zero]
  have v (t) : Van 0 (2*n) (combine x (datum n ((angle t).osc false) ((angle t).osc true))) := by
    rw [hz _ (Phase.circle_angle _)]
    exact fun k _ => by simp [jets]
  have e (t b) : ev 0 ((angle t).osc b) = angle t b := congrFun (Phase.start _) _
  funext i
  rcases i with ⟨_|_,j⟩
  · exact retain hl x (by simp [e]) (by simp [e]) (by rw [Phase.D_s]; simp [e])
      (by rw [Phase.D_c,map_neg]; simp [e]) (v 0) _
  · exact retain_other hl x (by simp [e]) (by simp [e]) (by rw [Phase.D_s]; simp [e])
      (by rw [Phase.D_c,map_neg]; simp [e]) (v Real.pi) _

theorem raw_poly (h : c^2+w^2=1) (n : ℕ) (x : Slot k → ℂ) :
    combine x (raw n c w) =
      w * (aeval c (lowPoly n (x ∘ some)) + x none • w^(2*n)) := by
  rw [mul_add,← datum_poly h,combine,combine,Fintype.sum_option]
  simp only [raw,Option.elim,Function.comp_apply,pow_succ w (2*n),mul_smul_comm]
  rw [add_comm,mul_comm w]

theorem interior (hl : large n k) (hp : p.circle) (ht : p.move t true ≠ 0)
    (x : Slot k → ℂ) (h : Van t (2*n-1) (combine x (clockRow n p))) : x = 0 := by
  have d : 2*n = 2*n-2+2 := by unfold large at hl; omega
  unfold clockRow at h
  rw [raw_poly (Phase.osc_circle hp),d,show 2*n-2+2-1 = 2*n-2+1 by omega] at h
  have hb := low_degree n (x ∘ some)
  have a := separate _ _ (Phase.D_c p) (Phase.D_s p) (Phase.osc_circle hp)
    (t := t) ht (x none) (d := 2*n-2) (p := lowPoly n (x ∘ some)) (by unfold large at hl; omega) h
  funext i
  cases i with
  | none => exact a.2
  | some i => exact congrFun (data_full hl (x ∘ some) a.1) i

theorem jets_combine {J : Type} [Fintype J] (t : ℝ) (x : J → ℂ) (u : J → Series) :
    jets t (combine x u) = ∑ j, x j • jets t (u j) := by
  funext k
  simp [jets,combine,map_sum,Finset.sum_apply]

theorem Bank.data_rank (U : Bank n) (hl : large n k) (hp : p.circle)
    (ht : p.move t true ≠ 0) (x : Slot k → ℂ) {a : ℂ}
    (h : (∑ i, x i • U.state (jets t (clockRow n p i))) = a • pin) : x = 0 := by
  refine interior hl hp ht x (U.state_rank (z := a) ?_)
  simp only [jets_combine,map_sum,map_smul,h]

end SwitchingUES.Waves
