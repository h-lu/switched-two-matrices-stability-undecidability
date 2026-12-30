module

public import SwitchingUES.Proof.Partitions
public import Mathlib.MeasureTheory.Function.Floor

/-! A countable concatenation with one independently selected finite partition per unit interval. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

def joinLaw {Y : Type} (F : ℕ → ℝ → Y) (t : ℝ) : Y := F ⌊t⌋₊ (t - ⌊t⌋₊)

variable {F : ℕ → ℝ → Mat n ℝ}

theorem join_listed (h : ∀ j, Listed A (F j)) : Listed A (joinLaw F) := by
  choose σ hσ e using fun j => measurable_selection (h j)
  have hm : Measurable (fun z : ℝ × ℕ => σ z.2 (z.1 - z.2)) :=
    measurable_from_prod_countable_left fun i => (hσ i).comp (measurable_id.sub_const (i:ℝ))
  refine ⟨joinLaw σ,(hm.comp (measurable_id.prodMk Nat.measurable_floor)).aemeasurable,?_⟩
  have he (i : ℕ) : ∀ᵐ (x : ℝ) ∂volume, 0 ≤ x - i → F i (x-i) = A (σ i (x-i)) :=
    (measurePreserving_sub_right volume (i:ℝ)).quasiMeasurePreserving.ae (ae_time.mp (e i))
  apply ae_time.mpr
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact fun h0 => hx ⌊x⌋₊ (sub_nonneg.mpr (Nat.floor_le h0))

theorem join_cell (F : ℕ → ℝ → Mat n ℝ) (j : ℕ) :
    shift (joinLaw F) j =ᵐ[volume.restrict (Ico (0:ℝ) 1)] F j := by
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  have e : ⌊t + j⌋₊ = j := (Nat.floor_eq_iff (add_nonneg ht.1 (Nat.cast_nonneg _))).mpr
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simp [joinLaw,shift,e]

theorem join_holds (h : ∀ j, Tiled A (F j) 1) : LocalHolds A (joinLaw F) := by
  apply tiled_local
  intro k
  induction k with
  | zero => simpa using tiled_nil A (joinLaw F)
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.append ((h k).congr (join_cell _ _).symm)

theorem join_step [NeZero n] (h : ∀ j, Listed A (F j)) (k : ℕ) :
    flow (joinLaw F) (k+1) = flow (F k) 1 * flow (joinLaw F) k := by
  have hc := listed_cap (join_listed h)
  rw [hc.cocycle (Nat.cast_nonneg _) zero_le_one,
    (hc.translated (Nat.cast_nonneg _)).interval_eq (listed_cap (h k)) zero_le_one (join_cell _ _)]

end SwitchingUES
