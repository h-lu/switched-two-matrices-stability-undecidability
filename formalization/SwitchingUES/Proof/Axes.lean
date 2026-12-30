module

public import SwitchingUES.Proof.ToneRank

/-! Homogeneous columns at infinity. The lower span is enlarged before homogenization to keep the degrees distinct. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open MvPolynomial

variable {n k : ℕ}

def Phase.axis (p : Phase) := p ≠ 0 ∧ p false^2+p true^2 = 0

theorem Phase.axis.dir {p : Phase} (h : p.axis) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ b, p b ≠ 0 ∧ p.osc b = mono d (p b) := by
  have ne (b) : p b ≠ 0 := by
    intro e
    apply h.1
    have a := h.2
    cases b
    · rw [e] at a
      have z : p true = 0 := by simpa using a
      funext i; cases i <;> assumption
    · rw [e] at a
      have z : p false = 0 := by simpa using a
      funext i; cases i <;> assumption
  have e {d b} {c : ℂ} (he : p.osc b = mono d c) : p.osc b = mono d (p b) := by
    have u : ev 0 (p.osc b) = p b := congrFun (Phase.start _) _
    rw [he,ev_mono] at u
    simp at u
    rwa [← u]
  have m (i : ℤ) : mono i 0 = 0 := AddMonoidAlgebra.single_zero _
  rcases mul_eq_zero.mp ((prod p).trans h.2) with a | a
  · refine ⟨-1,.inr rfl,fun b => ⟨ne _,?_⟩⟩
    cases b
    · exact e (c := p.psi/2) (by simp [osc,a,m])
    · exact e (c := p.psi*Complex.I/2) (by simp [osc,a,m])
  · refine ⟨1,.inl rfl,fun b => ⟨ne _,?_⟩⟩
    cases b
    · exact e (c := p.chi/2) (by simp [osc,a,m])
    · exact e (c := -(p.chi*Complex.I)/2) (by simp [osc,a,m])

theorem mono_pow (i : ℤ) (a : ℂ) (m : ℕ) : mono i a ^ m = mono (i*m) (a^m) := by
  induction m with
  | zero => simp [mono_eq]
  | succ m ih => rw [pow_succ,ih,mono_mul,Nat.cast_succ,mul_add,mul_one,pow_succ]

/-- These indices are used only for the additional homogeneous output tests. -/
abbrev Lower (n k : ℕ) := Option (Fin (n+2*k+1))
abbrev Upper (n k : ℕ) := Option (Lower n k)

def lower (i : Lower n k) : Ang :=
  i.elim (X true ^ (2*n+1)) (fun j => X true * X false ^ j.val)
def upper (i : Upper n k) : Ang := i.elim (markerPoly n) lower

def degree (i : Upper n k) : ℕ :=
  i.elim (bandSize n) fun row => row.elim (2*n+1) fun j => j.val+1

theorem degree_range (hl : large n k) (i : Upper n k) :
    0 < degree i ∧ degree i ≤ bandSize n := by
  unfold large at hl
  rcases i with _|_|j <;> simp [degree,bandSize]; omega

theorem degree_distinct (hl : large n k) : Function.Injective (degree (n := n) (k := k)) := by
  intro i j h
  unfold large at hl
  rcases i with _|_|i <;> rcases j with _|_|j <;> simp [degree,bandSize] at * <;> omega

theorem upper_count (hl : large n k) : Fintype.card (Upper n k) ≤ 2*n-1 := by
  unfold large at hl
  simp [Upper,Lower]; omega

theorem axis_columns (p : Phase) (d : ℤ)
    (hp : ∀ b, p b ≠ 0 ∧ p.osc b = mono d (p b)) (i : Upper n k) :
    ∃ c : ℂ, c ≠ 0 ∧ wave p (upper i) = mono (d * (degree i:ℤ)) c := by
  have u := hp true
  have v := hp false
  rcases i with _|_|j
  · refine ⟨_,mul_ne_zero u.1 (pow_ne_zero (2*n+5) v.1),?_⟩
    simp only [upper,degree,Option.elim,wave_marker,marker,u.2,v.2,mono_pow,mono_mul]
    congr 1
    unfold bandSize; push_cast; ring
  · refine ⟨_,pow_ne_zero (2*n+1) u.1,?_⟩
    simp only [upper,degree,Option.elim,lower,map_pow,wave_X,u.2,mono_pow]
  · refine ⟨_,mul_ne_zero u.1 (pow_ne_zero j.val v.1),?_⟩
    simp only [upper,degree,Option.elim,lower,map_mul,map_pow,wave_X,u.2,v.2,mono_pow,mono_mul]
    congr 1
    push_cast; ring

theorem upper_scale (p : Phase) (a : ℂ) (i : Upper n k) :
    wave (a • p) (upper i) = a ^ degree i • wave p (upper i) := by
  have u (b) : Phase.osc (a • p) b = a • p.osc b := by
    apply LaurentPolynomial.ext
    intro j
    cases b <;> simp only [Phase.osc,Phase.chi_scale,Phase.psi_scale,
      Bool.false_eq_true,ite_false,ite_true,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,mono_coeff] <;> split_ifs <;> ring
  rcases i with _|_|j
  · simp only [upper,degree,Option.elim,wave_marker,marker,u,
      LaurentPolynomial.smul_eq_C_mul,map_pow,bandSize]
    rw [show 2*n+6 = 2*n+5+1 from rfl,pow_succ _ (2*n+5), mul_pow]
    ring
  · simp only [upper,degree,Option.elim,lower,map_pow,wave_X,u,
      LaurentPolynomial.smul_eq_C_mul,mul_pow]
  · simp only [upper,degree,Option.elim,lower,map_mul,map_pow,wave_X,u,
      LaurentPolynomial.smul_eq_C_mul,mul_pow]
    rw [pow_succ]
    ring

end SwitchingUES.Waves
