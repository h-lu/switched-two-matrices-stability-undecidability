module

public import SwitchingUES.Proof.Rotors

/-! Normalized characteristic differential operator on jets and the exact driven plane equations. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

abbrev Jet := ℕ → ℂ
def shift (f : Jet) (j : ℕ) := f (j+1)
def flat (m : ℕ) (f : Jet) := ∀ k < m, f k = 0

def pin {n : ℕ} (i : Ax n) : ℂ := if i.2 then 0 else 1

namespace Bank
variable {n : ℕ} (U : Bank n)

def wt (s : Finset (Fin n)) : ℚ := ∏ i ∈ s, (U.w i : ℚ)⁻¹ ^ 2

def tune (s : Finset (Fin n)) (k : ℕ) : Jet →ₗ[ℂ] ℂ :=
  ∑ u ∈ s.powerset, (U.wt u : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : ℕ => ℂ)
    (k + 2 * u.card)

theorem tune_eq (s : Finset (Fin n)) (f : Jet) (k : ℕ) :
    U.tune s k f = ∑ u ∈ s.powerset, (U.wt u : ℂ) * f (k + 2 * u.card) := by
  simp [tune,LinearMap.sum_apply]

@[simp] theorem tune_empty (f : Jet) (k : ℕ) : U.tune ∅ k f = f k := by
  simp [tune_eq,wt]

theorem tune_shift (s : Finset (Fin n)) (f : Jet) (k : ℕ) :
    U.tune s k (shift f) = U.tune s (k+1) f := by
  simp only [tune_eq,shift]
  exact Finset.sum_congr rfl fun _ _ => by rw [Nat.add_right_comm]

theorem tune_cons {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (k : ℕ) (f : Jet) :
    U.tune (insert i s) k f = U.tune s k f + U.tune s (k+2) f / (U.w i : ℂ)^2 := by
  rw [tune_eq,Finset.sum_powerset_insert hi,tune_eq,tune_eq,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have e : i ∉ u := fun h => hi (Finset.mem_powerset.mp hu h)
  rw [Finset.card_insert_of_notMem e,show k + 2*(u.card+1) = k+2+2*u.card by omega,
    wt,Finset.prod_insert e,wt]
  push_cast
  ring

def force := U.tune .univ 0

def coord (a : Ax n) : Jet →ₗ[ℂ] ℂ :=
  if a.2 then (U.w a.1 : ℂ)⁻¹ • U.tune (Finset.univ.erase a.1) 0
  else ((U.w a.1 : ℂ)^2)⁻¹ • U.tune (Finset.univ.erase a.1) 1

def state : Jet →ₗ[ℂ] (Ax n → ℂ) := LinearMap.pi U.coord

theorem state_f (f : Jet) (a : Fin n) :
    U.state f (a,false) = U.tune (Finset.univ.erase a) 1 f / (U.w a : ℂ)^2 := by
  simp [state,coord,div_eq_inv_mul]

theorem state_t (f : Jet) (a : Fin n) :
    U.state f (a,true) = U.tune (Finset.univ.erase a) 0 f / (U.w a : ℂ) := by
  simp [state,coord,div_eq_inv_mul]

def rotate (x : Ax n → ℂ) (a : Ax n) : ℂ :=
  if a.2 then (U.w a.1 : ℂ) * x (a.1,false) else -((U.w a.1 : ℂ) * x (a.1,true))

theorem driven (f : Jet) (i : Ax n) :
    U.state (shift f) i = U.rotate (U.state f) i + pin i * U.force f := by
  rcases i with ⟨i,_|_⟩
  · have h := U.tune_cons (Finset.notMem_erase i Finset.univ) 0 f
    rw [Finset.insert_erase (Finset.mem_univ i)] at h
    simp only [rotate,pin,Bool.false_eq_true,ite_false,one_mul,force,
      state_f,state_t,tune_shift,h]
    field_simp [U.cw]
    ring
  · simp only [rotate,pin,ite_true,zero_mul,add_zero,state_t,tune_shift,state_f]
    field_simp [U.cw]

theorem tune_flat {s : Finset (Fin n)} {k d : ℕ} {f : Jet} (h : flat d f)
    (hk : k + 2 * s.card < d) : U.tune s k f = 0 := by
  rw [tune_eq]
  refine Finset.sum_eq_zero fun u hu => ?_
  have e := Finset.card_le_card (Finset.mem_powerset.mp hu)
  rw [h _ (by omega),mul_zero]

theorem state_flat {f : Jet} (h : flat (2*n) f) : U.state f = 0 := by
  funext a
  rcases a with ⟨a,b⟩
  have e : (Finset.univ.erase a).card = n-1 := by simp
  have u := a.isLt
  cases b
  · rw [state_f,U.tune_flat h (by omega),zero_div]; rfl
  · rw [state_t,U.tune_flat h (by omega),zero_div]; rfl

end Bank
end SwitchingUES.Waves
