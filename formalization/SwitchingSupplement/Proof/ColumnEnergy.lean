module

public import SwitchingSupplement.Proof.ColumnKey

/-! Weighted skew identity. Each Y block has inverse weight 1 + ξsᵢ. The undriven endpoint is skew also in Euclidean coordinates. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

variable {S : Detector p I J O} {ξ : ℚ} {s ρ : Point p}
  {v : Law} {x : ℝ → Vec (Space p I J)} {T : ℝ → Vec I} {t : ℝ}

def weights {A B : Type} (b : Point p) : Vec (A ⊕ Fin p × B) :=
  Sum.elim (fun _ => 1) (fun z => b z.1)

def wt (ξ : ℚ) (s : Point p) := fun i => (κ ξ s i)⁻¹

theorem bound (h : ξ ∈ Icc (0:ℚ) 1) (g : s ∈ cube p) (i : Fin p) :
    1 ≤ κ ξ s i ∧ κ ξ s i ≤ 2 := by
  have a : (ξ:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have b : s i ∈ Icc (0:ℝ) 1 := ⟨g.1 i,g.2 i⟩
  unfold κ
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg a.1 b.1)
  linarith [mul_le_mul a.2 b.2 b.1 zero_le_one]

theorem bounds {A B : Type} (h : ξ ∈ Icc (0:ℚ) 1) (g : s ∈ cube p) :
    ∀ i : A ⊕ Fin p × B, weights (wt ξ s) i ∈ Icc (1/2:ℝ) 1 := by
  rintro (a|⟨i,b⟩)
  · change (1:ℝ) ∈ Icc _ _; norm_num
  obtain ⟨l,u⟩ := bound h g i
  have z := zero_lt_one.trans_le l
  change (κ ξ s i)⁻¹ ∈ Icc _ _
  rw [mem_Icc,← one_div,le_div_iff₀ z,div_le_iff₀ z]
  constructor <;> linarith

theorem k_zero (S : Detector p I J O) (v c : ℝ) (w : Vec (Space p I J)) (e : I → Space p I J) :
    ∑ i, c * w (e i) * S.K v (w ∘ e) i = 0 := by
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (S.skew _ _)

theorem p_sum (S : Detector p I J O) (v z c : ℝ) (w : Vec (Space p I J)) (e : J → Space p I J) :
    ∑ j, c * w (e j) * S.U.drive v (w ∘ e) z j = c * (v*z*S.U.obs (w ∘ e)) := by
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← mul_assoc v z]
  exact congrArg (c * ·) (S.U.balance (w ∘ e) z v)

theorem sumX (S : Detector p I J O) (ξ : ℚ) (s : Point p) (v : ℝ) (w : Vec (Space p I J)) :
    ∑ i : X I J, 1 * w (.inl i) * move S ξ s v w (.inl i) =
      ∑ l, v * w zx * w (rr l false) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  change (∑ i, 1 * w (tx i) * S.K v (w ∘ tx) i) +
    ((∑ j, 1 * w (px j) * S.U.drive v (w ∘ px) (w zx) j) +
      1 * w zx * (-(v * S.U.obs (w ∘ px)) + v * ∑ l, w (rr l false))) = _
  rw [k_zero S,p_sum S,← Finset.mul_sum]
  ring

theorem sumY (S : Detector p I J O) (ξ : ℚ) (s : Point p) (v c : ℝ) (w : Vec (Space p I J))
    (l : Fin p) :
    ∑ i : Y I J, c * w (block l i) * move S ξ s v w (block l i) =
      -(c * κ ξ s l * v * w zx * w (rr l false)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool]
  change (∑ i, c * w (ty l i) * S.K v (w ∘ ty l) i) +
    ((∑ i, c * w (th l i) * S.K v (w ∘ th l) i) +
      ((∑ j, c * w (py l j) * S.U.drive v (w ∘ py l) (w (zy l)) j) +
        (c * w (zy l) * (-(v * S.U.obs (w ∘ py l)) + v * w (rr l false)) +
          (c * w (rr l true) * ((S.freq l:ℝ) * w (rr l false) - 0) +
            c * w (rr l false) * (-((S.freq l:ℝ)*w (rr l true)) -
              (v * w (zy l) + κ ξ s l * v * w zx)))))) = _
  rw [k_zero S,k_zero S,p_sum S]
  ring

theorem weighted (S : Detector p I J O) (v : ℝ) (w : Vec (Space p I J)) (b : Point p)
    (a : ∀ i, b i * κ ξ s i * v = v) :
    ∑ i, weights b i * w i * move S ξ s v w i = 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ i : X I J, 1 * w (.inl i) * move S ξ s v w (.inl i)) +
    (∑ l, ∑ i, b l * w (block l i) * move S ξ s v w (block l i)) = _
  simp only [sumX,sumY,a,Finset.sum_neg_distrib,add_neg_cancel]

theorem support (S : Detector p I J O) (ξ : ℚ) (b : Point p) (o : Out p J O) (i : Space p I J)
    (h : weights b i ≠ weights b o) : check S ξ o (warp S ξ (pin i)) = 0 := by
  have scale (j : Space p I J) (hj : weights b j = weights b o) :
      warp S ξ (pin i) j = 0 := by
    have ne : j ≠ i := fun hi => h (hi ▸ hj)
    simp [warp,pin,ne]
  rcases o with o|⟨l,o⟩
  · have e : warp S ξ (pin i) ∘ Sum.inl = 0 := funext fun _ => scale _ rfl
    exact (congrArg (checkX S o) e).trans (ratX S o).at_zero
  have e : warp S ξ (pin i) ∘ block l = 0 := funext fun _ => scale _ rfl
  exact (congrArg (checkY S ξ l o) e).trans (ratY S ξ l o).at_zero

theorem balanced (S : Detector p I J O) (h : ξ ∈ Icc (0:ℚ) 1) (g : s ∈ cube p) :
    (body S ξ s).Balanced (weights (wt ξ s)) (weights (wt ξ s)) := by
  refine ⟨bounds h g,bounds h g,fun v w => weighted S v w _ ?_,fun _ => support S ξ _,
    fun _ o => ((rational S ξ o).comp (u := warp S ξ) (rat_warp S ξ)).on_basis,?_⟩
  · intro i
    rw [wt,inv_mul_cancel₀ (zero_lt_one.trans_le (bound h g i).1).ne',one_mul]
  intro w
  have e (i : Space p I J) : weights (fun _ => (1:ℝ)) i = 1 := by cases i <;> rfl
  simpa only [body,e,one_mul] using weighted (ξ := ξ) (s := s) S 0 w (fun _ => 1) (by simp)

end SwitchingUES.Supplement.Column
