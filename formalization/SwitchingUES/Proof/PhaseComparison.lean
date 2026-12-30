module

public import SwitchingUES.Proof.Signal

/-! Comparison of two nonzero harmonics for solutions of the same law, and exclusion of isotropic solutions with zero constant coefficient. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

variable {n : ℕ} {U : Bank n} {v : Law} {x y : PathP n} {z w : Trace} {t : ℝ} {f g : Series}
    {i j : ℤ}

namespace Signal

theorem coef_ne (h : Signal U v t x z f) (e : f.coeff i ≠ 0) :
    (U.push f).coeff i ≠ 0 :=
  mul_ne_zero (U.mu_ne (h.band.bound e)) e

theorem pos (h : Signal U v t x z f) (ht : Top f i) (hn : f.coeff i ≠ 0)
    (he : f.coeff 0 = 0) : 0 < i :=
  h.possible.pos (ht.filter _) (h.coef_ne hn) (by simp [Bank.push,he])

theorem neg (h : Signal U v t x z f) (hl : Low f i) (hn : f.coeff i ≠ 0)
    (he : f.coeff 0 = 0) : i < 0 :=
  neg_pos.mp (h.star.pos hl.top_adj (by simp [hn]) (by simp [he]))

theorem truncated (h : Signal U v t x z f) (e : Signal U v t y w g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hi : 0 < i)
    (hg : g.coeff i = 0) (hj : 0 < j) : g.coeff j = 0 := by
  have ez := h.possible.truncated e.possible (ht.filter _) (h.coef_ne hn) hi
    (by simp [Bank.push,hg]) j hj
  exact not_ne_iff.mp fun hne => e.coef_ne hne ez

theorem vanish (h : Signal U v t x z f) (e : Signal U v t y w g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hi : 0 < i)
    (hg : g.coeff i = 0) (hz : g.coeff 0 = 0) : g = 0 := by
  by_contra ne
  obtain ⟨j,hj,he⟩ := highest ne
  exact he (h.truncated e ht hn hi hg (e.pos hj he hz))

theorem pilot (h : Signal U v t x z f) (e : Signal U v t y w g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hi : 0 < i) (hj : 0 < j) :
    g.coeff j * f.coeff i = g.coeff i * f.coeff j := by
  have he := h.truncated (e.sub (h.scale (g.coeff i / f.coeff i))) ht hn hi
    (by simp [div_mul_cancel₀ _ hn]) hj
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,sub_eq_zero] at he
  rw [he,mul_right_comm,div_mul_cancel₀ _ hn]

theorem equal (h : Signal U v t x z f) (e : Signal U v t y w g)
    (ht : Top f i) (hn : f.coeff i ≠ 0) (hi : 0 < i)
    (hg : f.coeff i = g.coeff i) (hz : f.coeff 0 = g.coeff 0) :
    ∀ r, 0 ≤ r → x r = y r ∧ z r = w r := by
  have eq := sub_eq_zero.mp (h.vanish (h.sub e) ht hn hi (by simp [hg]) (by simp [hz]))
  subst g
  exact h.agree e (fun a => hn (by rw [a]; rfl))

theorem real_scale (h : Signal U v t x z f) (hf : f ≠ 0) (he : f.coeff 0 = 0) :
    ∃ c : ℂ, (fun i => conj (x 0 i)) = c • x 0 ∧ conj (z 0) = c * z 0 := by
  obtain ⟨i,ht,hn⟩ := highest hf
  let c := (adj f).coeff i / f.coeff i
  have et := sub_eq_zero.mp (h.vanish (h.star.sub (h.scale c)) ht hn (h.pos ht hn he)
    (by simp [c,div_mul_cancel₀ _ hn]) (by simp [he]))
  have u := h.scale c
  rw [← et] at u
  exact ⟨c,h.star.agree u (fun e => hf (by simpa using congrArg adj e)) 0 le_rfl⟩

theorem isotropic (h : Signal U v t x z f) (he : f.coeff 0 = 0)
    (hz : energy (x 0) (z 0) = 0) : x 0 = 0 ∧ z 0 = 0 := by
  by_cases hf : f = 0
  · have e := h.eq.self_of_nhds
    have b : jets t 0 = 0 := by funext k; simp [jets]
    rw [hf,b,map_zero] at e
    have d := (h.flight.fixed h.time.le).trans hz
    rw [energy,e] at d
    simp [dot] at d
    exact h.flight.vanish h.time.le e d _ le_rfl
  obtain ⟨c,hx,hz'⟩ := h.real_scale hf he
  apply size_zero
  apply Complex.ofReal_eq_zero.mp
  rw [size_eq,hx,hz',dot]
  rw [energy,dot] at hz
  convert congrArg (c * ·) hz using 1
  · simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm]
  · rw [mul_zero]

end Signal

structure Pilot (N : ℤ) (a b c χ : ℂ) (f : Series) : Prop where
  pos : 2 < N
  even : Even N
  high : Top f N
  one : a ≠ 0
  two : b ≠ 0
  phase : χ ≠ 0
  lead : f.coeff N = a * χ^N
  next : f.coeff (N-2) = b * χ^(N-2)
  mean : f.coeff 0 = c

namespace Pilot

variable {N : ℤ} {a b c χ ψ : ℂ}

theorem nz (p : Pilot N a b c χ f) : f.coeff N ≠ 0 := by
  rw [p.lead]; exact mul_ne_zero p.one (zpow_ne_zero _ p.phase)

theorem relation (p : Pilot N a b c χ f) (q : Pilot N a b c ψ g)
    (h : Signal U v t x z f) (e : Signal U v t y w g) :
    ψ = χ ∨ ψ = -χ := by
  have hn := p.pos
  have eq := h.pilot e p.high p.nz (by omega) (show 0 < N-2 by omega)
  rw [q.next,p.lead,q.lead,p.next,zpow_sub₀ p.phase _ _,zpow_sub₀ q.phase _ _] at eq
  have u := p.phase
  have d := q.phase
  have i := p.one
  have j := p.two
  norm_num at eq
  field_simp at eq
  exact sq_eq_sq_iff_eq_or_eq_neg.mp eq.symm

theorem compare (p : Pilot N a b c χ f) (q : Pilot N a b c ψ g)
    (h : Signal U v t x z f) (e : Signal U v t y w g) :
    ∀ r, 0 ≤ r → x r = y r ∧ z r = w r := by
  have hn := p.pos
  apply h.equal e p.high p.nz (by omega) _ (p.mean.trans q.mean.symm)
  rw [p.lead,q.lead]
  rcases p.relation q h e with h|h
  · rw [h]
  rw [h,p.even.neg_zpow]

theorem tangent (p : Pilot N a b c χ f) (h : Signal U v t x z f)
    (e : Signal U v t y w g) {eta : ℂ}
    (lead : g.coeff N = (N:ℂ) * eta * f.coeff N)
    (next : g.coeff (N-2) = ((N:ℂ)-2) * eta * f.coeff (N-2))
    (mean : g.coeff 0 = 0) : eta = 0 ∧ y 0 = 0 ∧ w 0 = 0 := by
  have hn := p.pos
  have eq := h.pilot e p.high p.nz (by omega) (show 0 < N-2 by omega)
  rw [lead,next] at eq
  have nz : f.coeff (N-2) ≠ 0 := p.next.symm ▸ mul_ne_zero p.two (zpow_ne_zero _ p.phase)
  have he : eta = 0 := by
    apply (mul_eq_zero.mp (show eta * (f.coeff N * f.coeff (N-2)) = 0 from ?_)).resolve_right
      (mul_ne_zero p.nz nz)
    linear_combination -eq / 2
  have hg := h.vanish e p.high p.nz (by omega) (by rw [lead,he,mul_zero,zero_mul]) mean
  have u := h.sub e
  rw [hg,sub_zero] at u
  obtain ⟨h₁,h₂⟩ := u.agree h (fun e => p.nz (by rw [e]; rfl)) 0 le_rfl
  exact ⟨he,sub_eq_self.mp h₁,sub_eq_self.mp h₂⟩

end Pilot
end SwitchingUES.Waves
