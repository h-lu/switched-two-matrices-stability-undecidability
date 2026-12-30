module

public import SwitchingUES.Proof.LocalLaw

/-! Comparing the extreme coefficients in the bilinear energy identity. The transfer vectors will be the explicit resolvents of the rotation blocks. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open LaurentPolynomial
variable {J : Type} [Fintype J] {f g : Series} {i j k N : ℤ}

theorem Low.sub (h : Low f i) (e : Low g i) : Low (f-g) i :=
  fun j hj => by simp [h _ hj,e _ hj]

theorem Low.sum {J : Type} (s : Finset J) (u : J → Series) (h : ∀ j ∈ s, Low (u j) i) :
    Low (∑ j ∈ s, u j) i := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j hj => h _ hj k hk

theorem Band.sub (h : Band f N) (e : Band g N) : Band (f-g) N := ⟨h.1.sub e.1,h.2.sub e.2⟩

theorem Band.scale (h : Band f N) (c : ℂ) : Band (c • f) N :=
  ⟨h.1.scale _,fun j hj => by rw [AddMonoidAlgebra.coeff_smul_apply,h.2 _ hj,smul_zero]⟩

theorem Band.conj (h : Band f N) : Band (adj f) N :=
  ⟨by simpa using h.2.top_adj, fun i hi => by simp [h.1 _ (by omega : N < -i)]⟩

theorem Band.bound (h : Band f N) (e : f.coeff j ≠ 0) : |j| ≤ N :=
  abs_le.mpr ⟨le_of_not_gt (fun hu => e (h.2 _ hu)),le_of_not_gt (fun hu => e (h.1 _ hu))⟩

structure Response (J : Type) [Fintype J] where
  N : ℤ
  W : J → ℤ → ℂ
  real : ∀ a i, conj (W a (-i)) = W a i
  B : ℤ → ℝ
  diagonal : ∀ i, ∑ a, W a i * W a i = (B i : ℂ)
  positive : ∀ i, |i| ≤ N → 0 < B i
  unique : ∀ i j, |i| ≤ N → |j| ≤ N → B i = B j → |i| = |j|

namespace Response

variable (R : Response J)

def column (g : Series) (a : J) := filterBy (R.W a) g

def quad (g : Series) := ∑ a, R.column g a * R.column g a

def denom (g : Series) (b : ℂ) := C b - R.quad g

def Equation (v : Pencils.Law) (t : ℝ) (g : Series) (b : ℂ) :=
  ∀ᶠ r in near t, ev r (g*g) = (v r : ℂ) ^ 2 * ev r (R.denom g b)

def Possible (v : Pencils.Law) (t : ℝ) (g : Series) :=
  Band g R.N ∧ ∃ b, R.Equation v t g b

theorem top_quad (h : Top g j) : Top (R.quad g) (j+j) :=
  Top.sum _ _ (fun a _ => (h.filter (R.W a)).mul (h.filter (R.W a)))

theorem edge (h : Top g j) :
    (R.quad g).coeff (j+j) = R.B j * (g.coeff j * g.coeff j) := by
  rw [quad,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,← R.diagonal,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [column,(h.filter (R.W a)).product (h.filter (R.W a)),filter_coeff]
  ring

theorem top_denom (h : Top g j) {b : ℂ} (e : 0 < j ∨ b = 0) :
    Top (R.denom g b) (j+j) := by
  refine Top.sub ?_ (R.top_quad h)
  intro k hk
  rcases e with hp | rfl
  · rw [coeff_C,ite_eq_right (by omega)]
  simp

theorem denom_edge (h : Top g j) (hn : j ≠ 0) (b : ℂ) :
    (R.denom g b).coeff (j+j) = -(R.B j : ℂ) * (g.coeff j * g.coeff j) := by
  rw [denom,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,R.edge h,coeff_C,
    ite_eq_right (by omega),zero_sub,neg_mul]

theorem adj_denom (g : Series) (b : ℂ) : adj (R.denom g b) = R.denom (adj g) (conj b) := by
  have e (a) : adj (R.column g a) = R.column (adj g) a := by
    apply LaurentPolynomial.ext
    intro j
    simp [column,R.real]
  have h : adj (C b) = C (conj b) := by simpa only [neg_zero,mono_eq,T_zero,mul_one] using adj_mono 0 b
  simp only [denom,quad,map_sub,map_sum,map_mul,e,h]

variable {R} {v : Pencils.Law} {t : ℝ} {b c : ℂ}

theorem Equation.conj (h : R.Equation v t g b) : R.Equation v t (adj g) (conj b) := by
  filter_upwards [h] with r hr
  rw [← map_mul,← R.adj_denom,ev_adj,ev_adj,hr]
  simp

theorem Equation.cross (h : R.Equation v t f b) (e : R.Equation v t g c) :
    (f*f) * R.denom g c = (g*g) * R.denom f b := by
  apply series_eq (t := t)
  filter_upwards [h,e] with r hr er
  rw [map_mul,map_mul (ev r) (g*g),hr,er]
  ring

theorem Equation.compare (h : R.Equation v t f b) (e : R.Equation v t g c)
    (hf : Top f i) (hg : Top g j) (pi : 0 < i) (nj : j ≠ 0)
    (hi : f.coeff i ≠ 0) (hj : g.coeff j ≠ 0) :
    R.B i = R.B j ∧ (0 < j ∨ c = 0) := by
  have hx := h.cross e
  have eb : 0 < j ∨ c = 0 := by
    by_contra! hn
    have pj : j < 0 := lt_of_le_of_ne hn.1 nj
    have h₁ : Top (R.denom g c) 0 := by
      apply Top.sub _ ((R.top_quad hg).mono (by omega))
      exact fun a ha => by rw [coeff_C,ite_eq_right ha.ne]
    have h₂ := (hg.mul hg).mul (R.top_denom hf (b := b) (.inl pi))
    have ez := h₂ ((i+i)+0) (by omega)
    rw [← hx,(hf.mul hf).product h₁,hf.product hf,
      denom,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_C,ite_eq_left rfl,
      R.top_quad hg 0 (by omega),sub_zero] at ez
    exact mul_ne_zero (mul_ne_zero hi hi) hn.2 ez
  have he := congrArg (fun p : Series => p.coeff ((i+i)+(j+j))) hx
  rw [(hf.mul hf).product (R.top_denom hg eb),hf.product hf,R.denom_edge hg nj,
    add_comm (i+i),(hg.mul hg).product (R.top_denom hf (b := b) (.inl pi)),hg.product hg,
    R.denom_edge hf pi.ne'] at he
  refine ⟨?_,eb⟩
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hi hi) (mul_ne_zero hj hj))
  linear_combination he

end Response
end SwitchingUES.Waves
