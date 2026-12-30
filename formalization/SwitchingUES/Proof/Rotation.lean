module

public import SwitchingUES.Proof.Circuit
public import Mathlib.Tactic.Ring

/-! The rational rotation of (4.4) has no return on the real unit circle. An integer recurrence detects the obstruction modulo five. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

variable {H W : Type}


abbrev Plane := ℝ × ℝ

def circle (x : Plane) := x.1 ^ 2 + x.2 ^ 2 = 1

def turn (x : Plane) : Plane := ((3 * x.1 - 4 * x.2) / 5, (4 * x.1 + 3 * x.2) / 5)

theorem circle.turn {x : Plane} (h : circle x) : circle (Registers.turn x) := by
  unfold circle Registers.turn
  dsimp only
  unfold circle at h
  convert h using 1
  ring

def clockPoint (n : ℕ) : Plane := turn^[n] (1,0)

theorem clock_next (n : ℕ) : clockPoint (n+1) = turn (clockPoint n) :=
  Function.iterate_succ_apply' _ _ _

theorem clock_circle (n : ℕ) : circle (clockPoint n) := by
  induction n with
  | zero => change (1:ℝ)^2 + 0^2 = 1; norm_num
  | succ n ih => rw [clock_next]; exact ih.turn

private def realPart : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n + 2 => 6 * realPart (n+1) - 25 * realPart n

private theorem modFive (n : ℕ) : realPart (n+1) % 5 = 3 := by
  induction n with
  | zero => decide
  | succ n ih => rw [realPart]; omega

def scalar (x y : Plane) := x.1 * y.1 + x.2 * y.2

private theorem recurrence (x : Plane) (h : circle x) (n : ℕ) :
    5^n * scalar x (turn^[n] x) = (realPart n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    change (5:ℝ)^0 * (x.1*x.1 + x.2*x.2) = ((1:ℤ):ℝ)
    simpa [circle,pow_two] using h
  | one =>
    rw [realPart]
    simp only [Function.iterate_one, scalar, turn]
    unfold circle at h
    push_cast
    linear_combination 3 * h
  | more n h₀ h₁ =>
    rw [realPart]
    push_cast
    rw [← h₀,← h₁, Function.iterate_succ_apply' turn (n+1), Function.iterate_succ_apply' turn n]
    simp only [turn,scalar,pow_succ]
    ring

theorem no_return (x : Plane) (h : circle x) {n : ℕ} (hn : 0 < n) : turn^[n] x ≠ x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro e
  have b := recurrence x h (j+1)
  rw [e,show scalar x x = 1 from by simpa [circle,scalar,pow_two] using h,mul_one] at b
  have c : realPart (j+1) = 5^(j+1) := by exact_mod_cast b.symm
  have f := modFive j
  rw [c,pow_succ] at f
  omega

theorem clock_inj (f : ℕ → Plane) (hc : ∀ n, circle (f n))
    (he : ∀ n, f (n+1) = turn (f n)) : Function.Injective f := by
  have key (i j : ℕ) : f (i+j) = turn^[j] (f i) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc,he,ih,Function.iterate_succ_apply']
  have h (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij.le
    exact fun e => no_return _ (hc i) (by omega : 0 < k) ((key i k).symm.trans e.symm)
  intro i j heq
  exact le_antisymm (not_lt.mp (fun ht => h j i ht heq.symm))
    (not_lt.mp (fun ht => h i j ht heq))

end SwitchingUES.Registers
