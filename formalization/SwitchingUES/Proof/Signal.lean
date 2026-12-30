module

public import SwitchingUES.Proof.Flight

/-! Local finite-frequency representations of trajectories. The state determines the forcing almost everywhere with the original input. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

variable {n : ℕ} {U : Bank n} {v : Law} {x y : PathP n} {z w : Trace} {t : ℝ} {f g : Series}

@[simp] theorem jets_sub (t : ℝ) (f g : Series) : jets t (f-g) = jets t f - jets t g := by
  funext i; simp [jets]

@[simp] theorem jets_smul (t : ℝ) (c : ℂ) (f : Series) : jets t (c • f) = c • jets t f := by
  funext i; simp [jets]

theorem jets_adj (t : ℝ) (f : Series) (k : ℕ) : jets t (adj f) k = conj (jets t f k) := by
  rw [jets,jets,← ev_adj]
  congr 1
  apply LaurentPolynomial.ext
  intro j
  simp [freq]

theorem Bank.state_adj (U : Bank n) (t : ℝ) (f : Series) (i : Ax n) :
    U.state (jets t (adj f)) i = conj (U.state (jets t f) i) := by
  have e (s k) : U.tune s k (jets t (adj f)) = conj (U.tune s k (jets t f)) := by
    simp [Bank.tune_eq,jets_adj]
  rcases i with ⟨i,_|_⟩
  · rw [state_f,state_f,e]; simp
  · rw [state_t,state_t,e]; simp

theorem state_der (U : Bank n) (t : ℝ) (f : Series) (i : Ax n) :
    HasDerivAt (fun r => U.state (jets r f) i) (U.state (shift (jets t f)) i) t := by
  change HasDerivAt (fun r => U.coord i (jets r f)) (U.coord i (shift (jets t f))) t
  simp only [jets_shift,jet_symbol]
  have e (a : ℤ → ℂ) : filterBy a (D f) = D (filterBy a f) := by
    apply LaurentPolynomial.ext; intro j; simp [mul_left_comm]
  rw [e]
  exact deriv_ev _ _

structure Signal (U : Bank n) (v : Law) (t : ℝ) (x : PathP n) (z : Trace) (f : Series) : Prop where
  time : 0 < t
  flight : Flight U v x z
  band : Band f U.N
  eq : ∀ᶠ r in 𝓝 t, x r = U.state (jets r f)

namespace Signal

theorem sub (h : Signal U v t x z f) (e : Signal U v t y w g) :
    Signal U v t (fun r => x r - y r) (fun r => z r - w r) (f-g) := by
  refine ⟨h.time,h.flight.sub e.flight,h.band.sub e.band,?_⟩
  filter_upwards [h.eq,e.eq] with r ha hb
  rw [ha,hb,jets_sub,map_sub]

theorem scale (h : Signal U v t x z f) (c : ℂ) :
    Signal U v t (fun r => c • x r) (fun r => c * z r) (c • f) := by
  refine ⟨h.time,h.flight.scale c,h.band.scale c,?_⟩
  filter_upwards [h.eq] with r ha
  rw [ha,jets_smul,map_smul]

theorem star (h : Signal U v t x z f) :
    Signal U v t (fun r i => conj (x r i)) (fun r => conj (z r)) (adj f) := by
  refine ⟨h.time,h.flight.star,h.band.conj,?_⟩
  filter_upwards [h.eq] with r ha
  funext i
  rw [Bank.state_adj,ha]

theorem force (h : Signal U v t x z f) :
    ∀ᶠ r in near t, (v r : ℂ) * z r = ev r (U.push f) := by
  filter_upwards [localize (eventually_eventually_nhds.mpr h.eq),
    near_time h.time h.flight.dx] with r he hd
  let a : Ax n := (U.base,false)
  have e : HasDerivAt (fun s => x s a) (U.state (shift (jets r f)) a) r :=
    (state_der U r f a).congr_of_eventuallyEq (he.mono fun s e => congrFun e a)
  have u := (hd a).unique e
  rw [Bank.dr,he.self_of_nhds,U.driven,U.force_eval] at u
  exact mul_left_cancel₀ (show pin a ≠ 0 by simp [a,pin]) (add_left_cancel u)

theorem possible (h : Signal U v t x z f) : U.response.Possible v t (U.push f) := by
  refine ⟨U.push_band h.band,energy (x 0) (z 0),?_⟩
  filter_upwards [h.force,localize h.eq,localize (lt_mem_nhds h.time)] with r hr he ht
  have e : ev r (U.response.quad (U.push f)) = dot (x r) (x r) := by
    simp only [Response.quad,map_sum,map_mul,dot,he,U.state_eval r h.band]
  rw [map_mul,← hr,Response.denom,map_sub,ev_C,e,← h.flight.fixed ht.le,energy]
  ring

theorem ne_push (h : Signal U v t x z f) (hf : f ≠ 0) : U.push f ≠ 0 := by
  intro e
  apply hf
  apply U.push_inj h.band ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  rw [e,map_zero]

theorem sample (h : Signal U v t x z f) (hf : f ≠ 0) {P : ℝ → Prop}
    (he : ∀ᶠ r in near t, P r) : ∃ r, 0 < r ∧ P r ∧ v r ≠ 0 ∧ z r ≠ 0 := by
  by_contra! hn
  apply h.ne_push hf
  apply series_eq (t := t)
  filter_upwards [h.force,he,localize (lt_mem_nhds h.time)] with r hr hp ht
  rw [← hr,map_zero]
  by_cases a : v r = 0
  · simp [a]
  rw [hn _ ht hp a,mul_zero]

theorem agree (h : Signal U v t x z f) (e : Signal U v t y w f) (hf : f ≠ 0) :
    ∀ r, 0 ≤ r → x r = y r ∧ z r = w r := by
  obtain ⟨r,ht,⟨a,b,c,d⟩,hn,_⟩ :=
    h.sample hf (h.force.and (e.force.and (localize (h.eq.and e.eq))))
  exact h.flight.agree e.flight ht.le (c.trans d.symm)
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn) (a.trans b.symm))

end Signal
end SwitchingUES.Waves
