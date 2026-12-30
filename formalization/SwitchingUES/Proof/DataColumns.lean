module

public import SwitchingUES.Proof.ClockShort

/-! Endpoint orders of the data columns, including exact retention and the half-turn exchange. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


abbrev Endpoints (k : ℕ) := Bool × Fin k
abbrev Slot (k : ℕ) := Option (Endpoints k)

variable {n k : ℕ}

def large (n k : ℕ) := 2*k + 6 ≤ n

def branch (n j : ℕ) (c w : Series) := (1+c)^n * w^(2*j+1)
def datum (n : ℕ) (c w : Series) (i : Endpoints k) :=
  if i.1 then branch n i.2.val (-c) (-w) else branch n i.2.val c w

def raw (n : ℕ) (c w : Series) (i : Slot k) : Series :=
  i.elim (w ^ (2*n+1)) (datum n c w)

def clockRow (n : ℕ) (p : Phase) (i : Slot k) := raw n (p.osc false) (p.osc true) i

variable {c w : Series} {t : ℝ}

theorem branch_order (hc : ev t c = 1) (hw : ev t w = 0) (hd : ev t (D w) ≠ 0) (n j : ℕ) :
    Van t (2*j+1) (branch n j c w) ∧ ¬Van t (2*j+1+1) (branch n j c w) := by
  have u := van_exact hw hd (2*j+1)
  exact ⟨u.1.mul_start _,fun h => u.2 (Van.cancel h (by
    rw [map_pow,map_add,hc,map_one]
    norm_num))⟩

theorem branch_hidden (hc : ev t c = 1) (hd : ev t (D c) = 0) (n j : ℕ) :
    Van t (2*n) (branch n j (-c) w) := by
  have e : Van t (1+1) (1+ -c) := by
    rw [van_succ,van_succ,map_add,map_one,map_neg,hc,map_add,D_one,map_neg,
      zero_add,map_neg,hd]
    simp
  exact (e.pow n).mul_end _

private theorem visible_sum {u : Fin k → ℂ} {s : Finset (Fin k)}
    (hl : large n k) (hc : ev t c = 1) (hw : ev t w = 0) (hd : ev t (D w) ≠ 0)
    (h : Van t (2*n) (∑ j ∈ s, u j • branch n j c w)) :
    ∀ j ∈ s, u j = 0 := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | @insert i s hi ih =>
    have hn : i ∉ s := fun e => (hi i e).false
    rw [Finset.sum_insert hn] at h
    have e : Van t (2*i.val+1+1) (∑ j ∈ s, u j • branch n j c w) := by
      apply Van.sum
      intro j hj
      have a := hi j hj
      exact (((branch_order hc hw hd n j.val).1.mono (by omega)).scale _)
    have u0 : u i = 0 := by
      by_contra a
      have b := (h.mono (show 2*i.val+1+1 ≤ 2*n by unfold large at hl; omega)).sub e
      rw [add_sub_cancel_right,LaurentPolynomial.smul_eq_C_mul] at b
      exact (branch_order hc hw hd n i.val).2 (b.cancel (by rw [ev_C]; exact a))
    rw [u0,zero_smul,zero_add] at h
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact u0
    exact ih h j e

def combine {A : Type} [Fintype A] (x : A → ℂ) (y : A → Series) : Series :=
  ∑ i, x i • y i

theorem combine_data (x : Endpoints k → ℂ) :
    combine x (datum n c w) =
      (∑ j : Fin k, x (true,j) • branch n j.val (-c) (-w)) +
      (∑ j : Fin k, x (false,j) • branch n j.val c w) := by
  simp [combine,Fintype.sum_prod_type,datum]

theorem retain (hl : large n k) (x : Endpoints k → ℂ) (hc : ev t c = 1)
    (hw : ev t w = 0) (hd : ev t (D w) ≠ 0) (hdc : ev t (D c) = 0)
    (h : Van t (2*n) (combine x (datum n c w))) : ∀ j, x (false,j) = 0 := by
  have e : Van t (2*n) (∑ j : Fin k, x (true,j) • branch n j.val (-c) (-w)) :=
    Van.sum _ _ fun _ _ => (branch_hidden hc hdc _ _).scale _
  rw [combine_data] at h
  have b := h.sub e
  rw [add_sub_cancel_left] at b
  exact fun j => visible_sum (u := fun i => x (false,i)) hl hc hw hd b j (Finset.mem_univ _)

theorem retain_other (hl : large n k) (x : Endpoints k → ℂ) (hc : ev t c = -1)
    (hw : ev t w = 0) (hd : ev t (D w) ≠ 0) (hdc : ev t (D c) = 0)
    (h : Van t (2*n) (combine x (datum n c w))) : ∀ j, x (true,j) = 0 := by
  have a : ev t (-c) = 1 := by rw [map_neg,hc,neg_neg]
  have b : ev t (-w) = 0 := by rw [map_neg,hw,neg_zero]
  have d : ev t (D (-w)) ≠ 0 := by rw [map_neg,map_neg]; exact neg_ne_zero.mpr hd
  apply retain hl (fun i => x (!i.1,i.2)) a b d (by rw [map_neg,map_neg,hdc,neg_zero])
  rw [combine_data] at h ⊢
  simp only [neg_neg,Bool.not_true,Bool.not_false,add_comm] at h ⊢
  exact h

end SwitchingUES.Waves
