module

public import SwitchingUES.Proof.Clock

/-! Orders of vanishing of finite Fourier sums. Differentiation is the Euler derivation times i, including at complex phases. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open LaurentPolynomial

variable {f g : Series} {t : ℝ} {m n : ℕ}

def Van (t : ℝ) (n : ℕ) (f : Series) := flat n (jets t f)

@[simp] theorem van_zero (t : ℝ) (f : Series) : Van t 0 f := fun _ h => by omega

theorem van_succ : Van t (n+1) f ↔ ev t f = 0 ∧ Van t n (D f) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega),?_⟩
    unfold Van
    rw [← jets_shift]
    exact fun k hk => h (k+1) (by omega)
  · rintro ⟨h,e⟩ k hk
    cases k with
    | zero => rwa [jets_zero]
    | succ k =>
      unfold Van at e
      rw [← jets_shift] at e
      exact e k (by omega)

theorem Van.eval (h : Van t n f) (hn : 0 < n) : ev t f = 0 := by simpa using h 0 hn

theorem Van.mono (h : Van t n f) (le : m ≤ n) : Van t m f :=
  fun i hi => h i (hi.trans_le le)

theorem Van.add (h : Van t n f) (e : Van t n g) : Van t n (f+g) :=
  fun k hk => by simp [h _ hk,e _ hk]

theorem Van.sub (h : Van t n f) (e : Van t n g) : Van t n (f-g) :=
  fun k hk => by simp [h _ hk,e _ hk]

theorem Van.scale (h : Van t n f) (a : ℂ) : Van t n (a • f) :=
  fun k hk => by simp [h _ hk]

theorem Van.sum {J : Type} (s : Finset J) (x : J → Series) (h : ∀ i ∈ s, Van t n (x i)) :
    Van t n (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun k _ => by simp [jets]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Van.mul_end (h : Van t n f) (g : Series) : Van t n (f*g) := by
  induction n generalizing f g with
  | zero => exact van_zero _ _
  | succ n ih =>
    rw [van_succ,map_mul,h.eval (by omega),zero_mul,D_mul]
    exact ⟨rfl,(ih (van_succ.mp h).2 _).add (ih (h.mono (by omega)) _)⟩

theorem Van.mul_start (h : Van t n f) (g : Series) : Van t n (g*f) :=
  mul_comm f g ▸ h.mul_end g

theorem Van.mul (h : Van t n f) (e : Van t m g) : Van t (n+m) (f*g) := by
  induction n generalizing f m g with
  | zero => rw [zero_add]; exact e.mul_start _
  | succ n ih =>
    induction m generalizing g with
    | zero => rw [add_zero]; exact h.mul_end _
    | succ m inner =>
      rw [← Nat.add_assoc,van_succ,D_mul,map_mul,h.eval (by omega),zero_mul]
      refine ⟨rfl,?_⟩
      have b := ih (van_succ.mp h).2 e
      rw [show n+(m+1) = n+1+m by omega] at b
      exact b.add (inner (van_succ.mp e).2)

theorem Van.pow (h : Van t n f) (k : ℕ) : Van t (n*k) (f^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add,mul_one,pow_succ]; exact ih.mul h

theorem Van.cancel (h : Van t n (f*g)) (e : ev t f ≠ 0) : Van t n g := by
  induction n generalizing g with
  | zero => exact van_zero _ _
  | succ n ih =>
    obtain ⟨a,b⟩ := van_succ.mp h
    rw [map_mul] at a
    rw [D_mul] at b
    have hg := ih (h.mono (by omega))
    have hd := b.sub (hg.mul_start (D f))
    rw [add_sub_cancel_left] at hd
    exact van_succ.mpr ⟨(mul_eq_zero.mp a).resolve_left e,ih hd⟩

theorem D_c (a : ℂ) : D (C a) = 0 := by
  apply LaurentPolynomial.ext
  intro j
  rw [coeff_D,coeff_C]
  by_cases h : 0 = j
  · subst j; simp [freq]
  simp [h]

@[simp] theorem D_one : D 1 = 0 := by simpa using D_c 1

theorem D_pow (f : Series) (n : ℕ) : D (f^(n+1)) = (↑(n+1) : ℂ) • (D f * f^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n+1),D_mul,ih,Nat.cast_succ (n+1),add_smul,one_smul,
      smul_mul_assoc,mul_assoc,pow_succ f n, mul_comm (f^n * f)]

theorem van_exact (h : ev t f = 0) (hd : ev t (D f) ≠ 0) (k : ℕ) :
    Van t k (f^k) ∧ ¬Van t (k+1) (f^k) := by
  have hf : Van t (0+1) f := van_succ.mpr ⟨h,van_zero _ _⟩
  refine ⟨by simpa using hf.pow k,?_⟩
  induction k with
  | zero =>
    intro b
    have e := b.eval (by decide)
    simp at e
  | succ k ih =>
    intro b
    have e := (van_succ.mp b).2
    rw [D_pow,smul_eq_C_mul] at e
    exact ih ((e.cancel (by rw [ev_C]; exact_mod_cast Nat.succ_ne_zero k)).cancel hd)

end SwitchingUES.Waves
