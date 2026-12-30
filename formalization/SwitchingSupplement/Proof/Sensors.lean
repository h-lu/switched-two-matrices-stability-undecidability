module

public import SwitchingSupplement.Proof.Panels
public import SwitchingSupplement.Proof.ProductGraph

/-! Simultaneous rational readouts of all graph coordinates. Summing the squared minors ensures detection whenever the second phase coordinate is nonzero. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical

variable {n k d m r : ℕ}

abbrev Tap (d : ℕ) := Option (Fin (d+1)) ⊕ (Fin (d+1)) × Bool
abbrev BankRows (d n m : ℕ) := Tap d → Row (Tuple m (GridIx n))

def root : Tap d := .inl none
def port (i : Fin (d+1)) : Tap d := .inl (some i)
def spoke (i : Fin (d+1)) (b : Bool) : Tap d := .inr (i,b)

def pairValue (b : Bool) (x : ℂ) := if b then x.im else x.re

def waveValue (u : Vec (GridIx n)) (w : ℕ) (b : Bool) :=
  pairValue b (((u (project false):ℂ) + (u (project true):ℂ) * Complex.I)^w)

def read (R : BankRows d n m) (u : Vec (GridIx n)) (j : Tap d) := act (R j) (power m u)

variable (B : Setup n k) (S : Graph.System d k) (j : Fin (d+1) → Fin n)

def senses (R : BankRows d n m) :=
  (∀ (u : Vec (GridIx n)), u Waves.base = 1 → ∀ i b,
    read R u (spoke i b) = waveValue u (B.U.w (j i)) b) ∧
  ∀ (p : Phase) (a : Waves.Data k) (z : ℂ) (u : Vec (GridIx n)), p.circle →
    cx u = showAt (B.position p (cx a)) z p →
    0 ≤ read R u root ∧ (p true ≠ 0 → 0 < read R u root) ∧
      ∀ i, read R u (port i) = group a false (S.E i).rho * read R u root

def denominator : QPoly (GridIx n) := ∑ r : Selector n k, B.mark r ^ 2

def numerator (E : EdgeSystem k) : QPoly (GridIx n) :=
  ∑ r : Selector n k, B.mark r * B.numerator r E

def sensors : Tap d → QPoly (GridIx n) :=
  Sum.elim (fun t => t.elim (denominator B) (fun i => numerator B (S.E i)))
    (fun t => rename project (harmonic (B.U.w (j t.1)) t.2))

theorem wave_eval (u : Vec (GridIx n)) (w : ℕ) (b : Bool) :
    aeval u (rename project (harmonic w b)) = waveValue u w b := by
  rw [aeval_rename]
  induction w generalizing b with
  | zero => cases b <;> simp [harmonic,waveValue,pairValue]
  | succ w ih =>
    cases b <;> simp [harmonic,ih,waveValue,pairValue,pow_succ,Complex.mul_re,Complex.mul_im]
    ring

theorem wave_osc (x : Ax n → ℂ) (z : ℂ) (t : ℝ) (w : ℕ) (b : Bool) :
    waveValue (reVec (showAt x z (angle t))) w b = oscillator w t b := by
  rw [← wave_eval,aeval_rename,show reVec (showAt x z (angle t)) ∘ project = reVec (angle t)
    by funext i; simp [reVec,project],harmonic_value]

theorem den_eval {p : Phase} {a : Waves.Data k} {z : ℂ} {u : Vec (GridIx n)}
    (hp : p.circle) (hu : cx u = showAt (B.position p (cx a)) z p) :
    0 ≤ aeval u (denominator B) ∧ (p true ≠ 0 → 0 < aeval u (denominator B)) := by
  rw [denominator,map_sum]
  simp only [map_pow]
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),fun hw => ?_⟩
  obtain ⟨r,hr⟩ := full_rows (B.injective _ hp hw)
  have e : aeval u (B.mark r) ≠ 0 := by
    intro h
    apply hr
    rw [← B.mark_eq _ (B.position p (cx a)) z,← hu,← cast_eval,h,Complex.ofReal_zero]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r,Finset.mem_univ _,sq_pos_of_ne_zero e⟩

theorem num_eval (E : EdgeSystem k) {p : Phase} {a : Waves.Data k} {z : ℂ} {u : Vec (GridIx n)}
    (hu : cx u = showAt (B.position p (cx a)) z p) :
    aeval u (numerator B E) = group a false E.rho * aeval u (denominator B) := by
  rw [numerator,denominator,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => B.prop r E hu rfl

theorem senses_of {R : BankRows d n m} (h : ∀ u, u Waves.base = 1 → ∀ i,
    read R u i = aeval u (sensors B S j i)) : senses B S j R := by
  refine ⟨fun u hu i b => (h _ hu _).trans (wave_eval u _ b),?_⟩
  intro p a z u hp hu
  have g : u Waves.base = 1 :=
    Complex.ofReal_injective ((congrFun hu Waves.base).trans ((show_base ..).trans Complex.ofReal_one.symm))
  obtain ⟨c,e⟩ := den_eval B hp hu
  rw [h _ g]
  refine ⟨c,e,fun i => ?_⟩
  rw [h _ g]
  exact num_eval B _ hu

theorem sensors_exist : ∃ b, ∀ m ≥ b, ∃ R : BankRows d n m, senses B S j R := by
  choose N hN using fun i => Tensors.read (sensors B S j i) Waves.base
  refine ⟨Finset.univ.sup N,fun m h => ?_⟩
  choose f hf he using fun i => hN i m (le_trans (Finset.le_sup (Finset.mem_univ i)) h)
  choose R hr using hf
  exact ⟨R,senses_of B S j (fun u e i => (hr i _).symm.trans (he i u e))⟩

end SwitchingUES.Supplement.Lift
