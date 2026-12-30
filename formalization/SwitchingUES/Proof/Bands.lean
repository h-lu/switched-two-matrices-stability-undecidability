module

public import SwitchingUES.Proof.DataRank

/-! Support and constant coefficient of the contact data and the varying sign term. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


variable {m n k : ℕ} {M N : ℤ} {f g : Series}

namespace Band

theorem mono (h : Band f M) (e : M ≤ N) : Band f N :=
  ⟨h.1.mono e,fun _ hu => h.2 _ (by omega)⟩

theorem add (h : Band f N) (e : Band g N) : Band (f+g) N :=
  ⟨h.1.add e.1,fun _ hu => by simp [h.2 _ hu,e.2 _ hu]⟩

theorem mul (h : Band f M) (e : Band g N) : Band (f*g) (M+N) :=
  ⟨h.1.mul e.1,by rw [neg_add]; exact h.2.mul e.2⟩

theorem neg (h : Band f M) : Band (-f) M := by simpa using h.scale (-1)

theorem atom {i : ℤ} (h : |i| ≤ M) (c : ℂ) : Band (Waves.mono i c) M :=
  ⟨fun j u => by rw [mono_coeff,ite_eq_right (by rw [abs_le] at h; omega)],
    fun j u => by rw [mono_coeff,ite_eq_right (by rw [abs_le] at h; omega)]⟩

theorem const (a : ℂ) : Band (LaurentPolynomial.C a) 0 := by
  simpa only [mono_eq,LaurentPolynomial.T_zero,mul_one] using
    atom (show |(0 : ℤ)| ≤ 0 by decide) a

theorem one : Band 1 0 := by simpa using const 1
theorem pow (h : Band f M) (n : ℕ) : Band (f^n) (M * n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact ih.mul h

theorem combine {J : Type} [Fintype J] (x : J → ℂ) (u : J → Series) (h : ∀ i, Band (u i) M) :
    Band (Waves.combine x u) M :=
  ⟨Top.sum _ _ (fun _ _ => ((h _).scale _).1), Low.sum _ _ (fun _ _ => ((h _).scale _).2)⟩

theorem clock (p : Phase) (b : Bool) : Band (p.osc b) 1 := by
  cases b <;> exact (atom (by decide : |(1:ℤ)| ≤ 1) _).add (atom (by decide : |(-1:ℤ)| ≤ 1) _)

theorem deriv (h : Band f M) : Band (D f) M := ⟨h.1.filter _,h.2.filter _⟩

theorem branch {j : ℕ} (hl : large n k) (hj : j < k)
    (hc : Band f 1) (hw : Band g 1) : Band (Waves.branch n j f g) (2*n+1) := by
  have h := (((one.mono (by decide : (0:ℤ) ≤ 1)).add hc).pow n).mul (hw.pow (2*j+1))
  exact h.mono (by unfold large at hl; omega)

theorem raw (hl : large n k) (p : Phase) (i : Slot k) : Band (clockRow n p i) (2*n+1) := by
  rcases i with _|⟨b,j⟩
  · exact ((clock p true).pow (2*n+1)).mono (by omega)
  cases b
  · exact branch hl j.isLt (clock p false) (clock p true)
  · exact branch hl j.isLt (clock p false).neg (clock p true).neg

end Band

theorem zero_mean (p : Phase) (m : ℕ) :
    (p.osc true * p.osc false ^ m).coeff 0 = 0 := by
  have h := coeff_D (p.osc false ^ (m+1)) 0
  rw [D_pow,Phase.D_c,neg_mul,AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_neg,
    Finsupp.neg_apply,smul_eq_mul,freq] at h
  norm_num at h
  exact h.resolve_left (by exact_mod_cast Nat.succ_ne_zero m)

theorem zero_poly (p : Phase) (q : Polynomial ℂ) :
    (p.osc true * Polynomial.aeval (p.osc false) q).coeff 0 = 0 := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,← LaurentPolynomial.C_eq_algebraMap,mul_comm,coeff_cmul]
    simpa using congrArg (a * ·) (zero_mean p 0)
  | add q r h e => rw [map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h,e,add_zero]
  | monomial j a _ =>
    rw [map_mul,Polynomial.aeval_C,← LaurentPolynomial.C_eq_algebraMap,map_pow,Polynomial.aeval_X,
      mul_left_comm,coeff_cmul,zero_mean,mul_zero]

theorem raw_mean (p : Phase) (hp : p.circle) (i : Slot k) (n : ℕ) :
    (clockRow n p i).coeff 0 = 0 := by
  cases i with
  | none =>
    change (p.osc true ^ (2*n+1)).coeff 0 = 0
    have h := zero_poly p ((1-Polynomial.X^2)^n)
    rw [map_pow,map_sub,map_pow,map_one,Polynomial.aeval_X,show 1 - p.osc false^2 =
        p.osc true^2 by linear_combination -(Phase.osc_circle hp),
      ← pow_mul,← pow_succ'] at h
    exact h
  | some i =>
    change (datum n (p.osc false) (p.osc true) i).coeff 0 = 0
    rw [datum_curve (Phase.osc_circle hp)]
    exact zero_poly _ _

theorem combine_mean {J : Type} [Fintype J] (x : J → ℂ) (u : J → Series)
    (h : ∀ i, (u i).coeff 0 = 0) : (combine x u).coeff 0 = 0 := by
  simp [combine,Finsupp.finsetSum_apply,h]

end SwitchingUES.Waves
