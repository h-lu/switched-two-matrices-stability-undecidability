module

public import SwitchingSupplement.Proof.Coeffs

/-! Division-free reduction of the numerator, retaining the sign of the Cauchy index. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial FeedbackProof FeedbackProof.Eff Computable

def Below (p : UP) (k : ℕ) : Prop := ∀ a, k ≤ a → p.coeff a = 0

theorem Below.zero {p : UP} (h : Below p 0) : p = 0 := by
  ext i
  exact (h i (Nat.zero_le _)).trans (coeff_zero _).symm

theorem Below.down {p : UP} {n : ℕ} (h : Below p (n+1)) (e : p.coeff n = 0) :
    Below p n := by
  intro i hi
  rcases hi.eq_or_lt with rfl|a
  · exact e
  exact h _ a

theorem Below.exact {p : UP} {n : ℕ} (h : Below p (n+1)) (e : p.coeff n ≠ 0) :
    p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr h) e

theorem estimate (i : ℕ) (v : Env) (p : RP) : Below (up i v p) (mass p+1) :=
  fun _ ha => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_bound i v p) ha)

def cut (i d k : ℕ) (f g : RP) : RP :=
  let a := coeff i d f
  let b := coeff i k g
  minus (times (sqr a) g)
    (times (times a b) (times f (power (vr i) (k-d))))

variable {i d k : ℕ} {f g : RP} {v : Env}

theorem cut_eq (i d k : ℕ) (v : Env) (f g : RP) :
    up i v (cut i d k f g) =
      C ((up i v f).coeff d ^ 2) * up i v g -
      C ((up i v f).coeff d * (up i v g).coeff k) * (up i v f * X^(k-d)) := by
  simp only [cut,up_minus,up_times,up_sqr,up_power,up_vr,const_coeff,map_mul,map_pow]

theorem cut_below (h : Below (up i v f) (d+1)) (b : Below (up i v g) (k+1)) (le : d ≤ k) :
    Below (up i v (cut i d k f g)) k := by
  rw [cut_eq]
  intro n hn
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega : k-d ≤ n)]
  rcases hn.eq_or_lt with rfl|l
  · rw [Nat.sub_sub_self le]; ring
  rw [b n l,h (n-(k-d)) (by omega)]
  ring

theorem cut_index (h : (up i v f).coeff d ≠ 0) (k : ℕ) (g : RP) :
    index (up i v f) (up i v (cut i d k f g)) = index (up i v f) (up i v g) := by
  rw [cut_eq]
  let a := C ((up i v f).coeff d * (up i v g).coeff k)
  let u := C ((up i v f).coeff d ^ 2) * up i v g
  rw [show u - a * (up i v f * X^(k-d)) = u + (-(a * X^(k-d))) * up i v f by ring,
    perturb]
  exact rescale (sq_pos_of_ne_zero h) _ _

def slide (i d : ℕ) (f g : RP) : ℕ → RP
  | 0 => g
  | l+1 => cut i d (mass g - l) f (slide i d f g l)

def remainder (i d : ℕ) (f g : RP) := slide i d f g (mass g + 1 - d)

theorem remainder_spec (h : Below (up i v f) (d+1)) (e : (up i v f).coeff d ≠ 0) (g : RP) :
    Below (up i v (remainder i d f g)) d ∧
    index (up i v f) (up i v (remainder i d f g)) = index (up i v f) (up i v g) := by
  have run (l : ℕ) (hl : l ≤ mass g + 1 - d) :
      Below (up i v (slide i d f g l)) (mass g + 1 - l) ∧
      index (up i v f) (up i v (slide i d f g l)) = index (up i v f) (up i v g) := by
    induction l with
    | zero => exact ⟨estimate i v g,rfl⟩
    | succ l ih =>
      obtain ⟨a,u⟩ := ih (by omega)
      rw [show mass g + 1 - l = mass g - l + 1 by omega] at a
      rw [slide,cut_index e,u,show mass g + 1 - (l+1) = mass g - l by omega]
      exact ⟨cut_below h a (by omega),rfl⟩
  obtain ⟨b,q⟩ := run _ le_rfl
  exact ⟨fun n hn => b n (by omega),q⟩

section
variable {Z : Type} [Primcodable Z] {j a b : Z → ℕ} {u w : Z → RP}

@[fun_prop] theorem cCut (hj : Computable j) (ha : Computable a) (hb : Computable b)
    (hu : Computable u) (hw : Computable w) :
    Computable fun z => cut (j z) (a z) (b z) (u z) (w z) := by
  unfold cut
  fun_prop

@[fun_prop] theorem cSlide (hj : Computable j) (ha : Computable a) (hu : Computable u)
    (hw : Computable w) (hb : Computable b) :
    Computable fun z => slide (j z) (a z) (u z) (w z) (b z) :=
  recur (a := fun z => slide (j z) (a z) (u z) (w z))
    (step := fun t => cut (j t.1) (a t.1) (mass (w t.1) - t.2.1) (u t.1) t.2.2)
    hb hw (by fun_prop) (fun _ _ => rfl)

@[fun_prop] theorem cRemainder (hj : Computable j) (ha : Computable a) (hu : Computable u)
    (hw : Computable w) :
    Computable fun z => remainder (j z) (a z) (u z) (w z) := by
  unfold remainder
  fun_prop
end

end SwitchingUES.Supplement.QE
