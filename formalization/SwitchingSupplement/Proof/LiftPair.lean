module

public import SwitchingSupplement.Proof.Transfer

/-! Assemble the rational coefficient matrices of the strictly Metzler pair and transfer all the common conclusions. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


variable {p n l d : ℕ}

theorem cast_mul (P : Rect n l ℚ) (R : Rect l d ℚ) :
    castM (P * R) = castM P * castM R := Matrix.map_mul (f := Rat.castHom ℝ)

def bias (H : Pair p) : Mat H.order ℚ := H.second.map Aff.bias
def coeff (H : Pair p) (i : Fin p) : Mat H.order ℚ := H.second.map fun f => f.slope i

theorem affine (H : Pair p) (s : Point p) :
    H.eval s 1 = castM (bias H) + ∑ i, s i • castM (coeff H i) := by
  ext i j
  simp [Pair.eval,castM,bias,coeff,Matrix.sum_apply,Aff.eval,mul_comm]

variable (H : Pair p) (hl : 0 < l) (P : Rect H.order l ℚ) (R : Rect l H.order ℚ) (Q : Fin 2 → Mat l ℚ)

def change (P : Rect n l ℚ) (R : Rect l n ℚ) (Q : Mat l ℚ) (A : Mat n ℚ) :=
  Q + R * (A * P - P * Q)

theorem real_change (P : Rect n l ℚ) (R : Rect l n ℚ) (Q : Mat l ℚ) (A : Mat n ℚ) :
    castM (change P R Q A) =
      castM Q + castM R * (castM A * castM P - castM P * castM Q) := by
  have a (X Y : Mat l ℚ) : castM (X+Y) = castM X + castM Y :=
    Matrix.map_add _ Rat.cast_add _ _
  have b (X Y : Rect n l ℚ) : castM (X-Y) = castM X - castM Y :=
    Matrix.map_sub _ Rat.cast_sub _ _
  rw [change,a,cast_mul,b,cast_mul,cast_mul]

def lifted : Pair p where
  order := l
  positive := hl
  first := change P R (Q 0) H.first
  second := Matrix.of fun i j =>
    ⟨change P R (Q 1) (bias H) i j,fun a => (R * (coeff H a * P)) i j⟩

theorem evaluation (s : Point p) :
    (lifted H hl P R Q).eval s = adjust (castM P) (castM R) (castF Q) (H.eval s) := by
  funext j
  fin_cases j
  · exact real_change P R (Q 0) H.first
  change (lifted H hl P R Q).eval s 1 =
    castM (Q 1) + castM R * (H.eval s 1 * castM P - castM P * castM (Q 1))
  rw [affine,affine]
  change castM (change P R (Q 1) (bias H)) +
    (∑ i, s i • castM (R * (coeff H i * P))) = _
  simp only [real_change,cast_mul,Matrix.add_mul,Matrix.sum_mul,Matrix.smul_mul]
  rw [add_sub_right_comm,Matrix.mul_add,Matrix.mul_sum,add_assoc]
  simp only [Matrix.mul_smul]

variable {H} {K : Set (Point p)} {k : Fin H.order}

theorem lift_spec (x : Realizes H K)
    (r : ∀ s t, (H.eval s 1 - H.eval t 1).rank ≤ 1)
    (a : ∀ j, castM P k j = 1) (b : castM P * castM R = 1)
    (w : ∀ s ∈ cube p, StrictMetzler (adjust (castM P) (castM R) (castF Q) (H.eval s))) :
    Realizes (lifted H hl P R Q) K ∧ PositivePair (lifted H hl P R Q) := by
  have z : ∀ s ∈ cube p, StrictMetzler ((lifted H hl P R Q).eval s) := by
    simp_rw [evaluation]
    exact w
  refine ⟨transfer x z a b ?_,z,fun s _ t _ => ?_⟩
  · intro s j
    rw [evaluation]
    exact quotient _ _ _ b _ _
  rw [evaluation,evaluation]
  exact rank _ _ _ _ _ (r s t)

end SwitchingUES.Supplement.Positive
