module

public import SwitchingUES.Proof.GridAlgorithms
public import SwitchingUES.Proof.Reuse.ComputableLog

/-! The two finite certificate searches and their correctness. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open FeedbackProof.Eff Computable Tables
open Real (exp)

def above (r : Raw) (q : ℚ) (N k : ℕ) (z : ℚ) : Prop :=
  0 < N ∧ 0 < k ∧
    (∀ U ∈ products r ((N:ℚ)/k) k, mass r.2.1 U ≤ z) ∧
    (↑(z + tol (radius r) N k) : ℝ) < exp (↑(q*N:ℚ))

def below (r : Raw) (q : ℚ) (N k : ℕ) (z : ℚ) : Prop :=
  0 < N ∧ 0 < k ∧
    (∃ U ∈ products r ((N:ℚ)/k) k, (r.2.1:ℚ) * (z + tol (radius r) N k) < |tr r.2.1 U|) ∧
    exp (↑(q*N:ℚ)) < (z:ℝ)

theorem above_correct (a : Input) (q : ℚ) :
    inputGrowth a < (q:ℝ) ↔ ∃ N k z, above a.raw q N k z := by
  let : NeZero a.order := ⟨a.hn.ne'⟩
  let : NeZero a.modes := ⟨a.hm.ne'⟩
  rw [inputGrowth,upper_grid_iff (radius_bound a)]
  refine exists_congr fun N => exists_congr fun k => exists_congr fun z => ?_
  unfold above
  rw [Rat.cast_mul,Rat.cast_natCast]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  have eq (M) := products_correct a ((N:ℚ)/k) k M
  simp only [Rat.cast_div,Rat.cast_natCast] at eq
  constructor
  · intro h U hu
    have hv := h _ ((eq _).mpr ⟨U,hu,rfl⟩)
    rw [← mass_correct] at hv
    exact_mod_cast hv
  intro h M hm
  obtain ⟨U,hu,rfl⟩ := (eq _).mp hm
  rw [← mass_correct]
  exact_mod_cast h U hu

private theorem between_trace {d x y z : ℝ} (hd : 0 < d) :
    d*x + d*y < z ↔ ∃ b : ℚ, d * ((b:ℝ)+y) < z ∧ x < (b:ℝ) := by
  rw [← mul_add,← lt_div_iff₀' hd,← lt_sub_iff_add_lt]
  constructor
  · intro h
    obtain ⟨b,h1,h2⟩ := exists_rat_btwn h
    exact ⟨b,(lt_div_iff₀' hd).mp (lt_sub_iff_add_lt.mp h2),h1⟩
  rintro ⟨b,hb,h⟩
  exact h.trans (lt_sub_iff_add_lt.mpr ((lt_div_iff₀' hd).mpr hb))

theorem below_correct (a : Input) (q : ℚ) :
    (q:ℝ) < inputGrowth a ↔ ∃ N k z, below a.raw q N k z := by
  let : NeZero a.order := ⟨a.hn.ne'⟩
  let : NeZero a.modes := ⟨a.hm.ne'⟩
  rw [inputGrowth,lower_grid_iff (radius_bound a)]
  refine exists_congr fun N => exists_congr fun k => ?_
  have eq (M) := products_correct a ((N:ℚ)/k) k M
  simp only [Rat.cast_div,Rat.cast_natCast] at eq
  have hd : (0:ℝ) < a.order := by exact_mod_cast a.hn
  simp only [below,Rat.cast_mul,Rat.cast_natCast,show a.raw.2.1 = a.order from rfl]
  constructor
  · rintro ⟨hN,hk,M,hm,h⟩
    obtain ⟨U,hu,rfl⟩ := (eq M).mp hm
    obtain ⟨z,hz,hx⟩ := (between_trace hd).mp h
    rw [← trace_correct] at hz
    exact ⟨z,hN,hk,⟨U,hu,by exact_mod_cast hz⟩,hx⟩
  rintro ⟨z,hN,hk,⟨U,hu,hz⟩,hx⟩
  refine ⟨hN,hk,_,(eq _).mpr ⟨U,hu,rfl⟩,(between_trace hd).mpr ⟨z,?_,hx⟩⟩
  rw [← trace_correct]
  exact_mod_cast hz

variable {X : Type} [Primcodable X] {r : X → Raw} {q z : X → ℚ} {N k : X → ℕ}

theorem semi_above (hr : Computable r) (hq : Computable q)
    (hN : Computable N) (hk : Computable k) (hz : Computable z) :
    Semi (fun _ => True) fun x => above (r x) (q x) (N x) (k x) (z x) := by
  have h := cProducts hr (qDiv (qNat hN) (qNat hk)) hk
  have h' := all_mem h (r := fun x U => mass (r x).2.1 U ≤ z x)
    (qLe (cMass (fst.comp (snd.comp (hr.comp fst))) snd) (hz.comp fst))
  exact (semi_of_comp (natLt (const 0) hN)).and
    ((semi_of_comp (natLt (const 0) hk)).and ((semi_of_comp h').and
      (semi_of_re (cbelow_exp (qMul hq (qNat hN)) (qAdd hz (cTol (cRadius.comp hr) hN hk))))))

theorem semi_below (hr : Computable r) (hq : Computable q)
    (hN : Computable N) (hk : Computable k) (hz : Computable z) :
    Semi (fun _ => True) fun x => below (r x) (q x) (N x) (k x) (z x) := by
  have h := cProducts hr (qDiv (qNat hN) (qNat hk)) hk
  have hn : Computable fun x => (r x).2.1 := fst.comp (snd.comp hr)
  have hv := qMul (qNat hn) (qAdd hz (cTol (cRadius.comp hr) hN hk))
  have h' := ex_mem h (r := fun x U => ((r x).2.1:ℚ) *
    (z x + tol (radius (r x)) (N x) (k x)) < |tr (r x).2.1 U|)
    (qLt (hv.comp fst) (qAbs (cTr (hn.comp fst) snd)))
  have he := exp_both (D := fun _ => True) (qMul hq (qNat hN))
  exact (semi_of_comp (natLt (const 0) hN)).and
    ((semi_of_comp (natLt (const 0) hk)).and ((semi_of_comp h').and
      (he.2.atQ Computable.id (fun _ _ => trivial) hz)))

end SwitchingUES
