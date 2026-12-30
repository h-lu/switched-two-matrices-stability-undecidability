module

public import SwitchingUES.Proof.Criteria
public import SwitchingUES.Proof.Table

/-! Exact rational tables for finite Euler products. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open FeedbackProof.Eff
namespace Tables

def entry (U : Rows) (i j : ℕ) := (((U[i]?).getD [])[j]?).getD 0

def toMat (n : ℕ) (U : Rows) : Mat n ℝ :=
  Matrix.of fun i j => (entry U i j : ℝ)

def make (n : ℕ) (g : ℕ → ℕ → ℚ) : Rows := tab n fun i => tab n (g i)

def unit (n : ℕ) : Rows := make n fun i j => if i = j then 1 else 0

def factor (n : ℕ) (u : ℚ) (U : Rows) : Rows :=
  make n fun i j => (if i = j then 1 else 0) + u * entry U i j

def mul (n : ℕ) (U V : Rows) : Rows :=
  make n fun i j => ∑ k ∈ Finset.range n, entry U i k * entry V k j

def mass (n : ℕ) (U : Rows) : ℚ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |entry U i j|

def tr (n : ℕ) (U : Rows) : ℚ := ∑ i ∈ Finset.range n, entry U i i

def radius (r : Raw) : ℕ :=
  (∑ i ∈ Finset.range r.1, mass r.2.1 ((r.2.2[i]?).getD [])).num.natAbs

def extend (r : Raw) (u : ℚ) (l : List Rows) :=
  r.2.2.flatMap fun U => l.map fun V => mul r.2.1 (factor r.2.1 u U) V

def products (r : Raw) (u : ℚ) : ℕ → List Rows
  | 0 => [unit r.2.1]
  | k+1 => extend r u (products r u k)

theorem make_entry (n : ℕ) (g : ℕ → ℕ → ℚ) (i j : Fin n) :
    entry (make n g) i j = g i j := by
  rw [make,entry,lookup i.isLt,lookup j.isLt]

theorem of_rows (M : Mat n ℚ) : toMat n (rowsOf M) = M.map (fun q => (q:ℝ)) := by
  ext i j
  simp only [toMat,Matrix.of_apply,rowsOf,rowOf,entry,List.getElem?_ofFn,
    i.isLt,j.isLt,dite_true,Option.getD_some,Matrix.map_apply]

theorem unit_correct (n : ℕ) : toMat n (unit n) = 1 := by
  ext i j
  rw [toMat,Matrix.of_apply,unit,make_entry,Matrix.one_apply]
  by_cases h : i = j <;> simp [Fin.val_inj,h]

theorem factor_correct (n : ℕ) (u : ℚ) (U : Rows) :
    toMat n (factor n u U) = step (u:ℝ) (toMat n U) := by
  ext i j
  simp only [toMat,Matrix.of_apply,factor,make_entry,step,Matrix.add_apply,Matrix.one_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.val_inj]
  by_cases h : i = j <;> simp [h]

theorem mul_correct (n : ℕ) (U V : Rows) :
    toMat n (mul n U V) = toMat n U * toMat n V := by
  ext i j
  rw [toMat,Matrix.of_apply,mul,make_entry,Matrix.mul_apply,← Fin.sum_univ_eq_sum_range]
  simp [toMat]

theorem mass_correct (n : ℕ) (U : Rows) : (mass n U : ℝ) = size (toMat n U) := by
  simp only [mass,size,← Fin.sum_univ_eq_sum_range,toMat,Matrix.of_apply]
  push_cast
  rfl

theorem trace_correct (n : ℕ) (U : Rows) : (tr n U : ℝ) = (toMat n U).trace := by
  simp [tr,Matrix.trace,toMat,← Fin.sum_univ_eq_sum_range]

theorem radius_bound (a : Input) (i : Fin a.modes) : ‖a.real i‖ ≤ (radius a.raw : ℝ) := by
  let q := ∑ i ∈ Finset.range a.modes, mass a.order ((a.raw.2.2[i]?).getD [])
  have hsum : (q:ℝ) = ∑ j, size (a.real j) := by
    unfold q
    rw [← Fin.sum_univ_eq_sum_range,Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Input.raw,List.getElem?_ofFn,j.isLt,dite_true,Option.getD_some,
      mass_correct,of_rows,Input.real]
  have h : ‖a.real i‖ ≤ (q:ℝ) := (norm_le_size _).trans
    ((Finset.single_le_sum (fun j _ => size_nonneg (a.real j)) (Finset.mem_univ i)).trans_eq hsum.symm)
  refine h.trans ?_
  change (q:ℝ) ≤ (q.num.natAbs:ℝ)
  have hq : (q.num:ℝ) / q.den = (q:ℝ) := by exact_mod_cast q.num_div_den
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  have he : (q.num:ℝ) ≤ (q.num.natAbs:ℝ) := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr (by omega)
  rw [← hq,div_le_iff₀ (by linarith : (0:ℝ) < q.den)]
  exact he.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)

theorem products_correct (a : Input) (u : ℚ) (k : ℕ) (M : Mat a.order ℝ) :
    M ∈ grid a.real (u:ℝ) k ↔
      ∃ U ∈ products a.raw u k, toMat a.order U = M := by
  induction k generalizing M with
  | zero => simp [grid,products,unit_correct,show a.raw.2.1 = a.order from rfl,eq_comm]
  | succ k ih =>
    rw [grid,products]
    constructor
    · rintro ⟨i,N,hn,rfl⟩
      obtain ⟨V,hv,rfl⟩ := (ih N).mp hn
      have hi : rowsOf (a.data i) ∈ a.raw.2.2 := List.mem_ofFn.mpr ⟨i,rfl⟩
      refine ⟨_,List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨V,hv,rfl⟩⟩,?_⟩
      rw [show a.raw.2.1 = a.order from rfl,mul_correct,factor_correct,of_rows]
      rfl
    · rintro ⟨U,hu,rfl⟩
      obtain ⟨W,hw,he⟩ := List.mem_flatMap.mp hu
      obtain ⟨V,hv,rfl⟩ := List.mem_map.mp he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      refine ⟨i,_,(ih _).mpr ⟨_,hv,rfl⟩,?_⟩
      rw [show a.raw.2.1 = a.order from rfl,mul_correct,factor_correct,of_rows]
      rfl

end Tables
end SwitchingUES
