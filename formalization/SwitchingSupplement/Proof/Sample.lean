module

public import SwitchingSupplement.Proof.Query
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Sampling conjunctions at roots of equations, stationary points and the two tails. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial

theorem between (p : UP) {x y : ℝ} (hx : 0 < p.eval x)
    (h : ∀ z ∈ uIcc x y, p.eval z ≠ 0) : 0 < p.eval y := by
  by_contra! hy
  rcases le_total x y with e | e
  · obtain ⟨z,hz,u⟩ := intermediate_value_Icc' e p.continuous.continuousOn (show (0:ℝ) ∈ _
      from ⟨hy,hx.le⟩)
    rw [uIcc_of_le e] at h
    exact h z hz u
  obtain ⟨z,hz,u⟩ := intermediate_value_Icc e p.continuous.continuousOn (show (0:ℝ) ∈ _
    from ⟨hy,hx.le⟩)
  rw [uIcc_of_ge e] at h
  exact h z hz u

theorem sample {p : UP} {x : ℝ} (hx : p.eval x ≠ 0) (P : ℝ → Prop)
    (h : ∀ y, (∀ z ∈ uIcc x y, p.eval z ≠ 0) → P y) :
    (∀ᶠ y in atTop, P y) ∨ (∀ᶠ y in atBot, P y) ∨ (∃ z ∈ roots p.derivative, P z) := by
  have hn : p ≠ 0 := by intro e; simp [e] at hx
  let U := (roots p).filter (x < ·)
  let V := (roots p).filter (· < x)
  by_cases hu : U.Nonempty
  · by_cases hv : V.Nonempty
    · let a := V.max' hv
      let b := U.min' hu
      obtain ⟨ha,ax⟩ := Finset.mem_filter.mp (V.max'_mem hv)
      obtain ⟨hb,xb⟩ := Finset.mem_filter.mp (U.min'_mem hu)
      have hax : a < x := ax
      have hxb : x < b := xb
      have p0 : p.eval a = 0 := (roots_spec hn).mp ha
      have p1 : p.eval b = 0 := (roots_spec hn).mp hb
      obtain ⟨z,hz,d⟩ := exists_hasDerivAt_eq_zero (hax.trans hxb)
        p.continuous.continuousOn (p0.trans p1.symm) (fun y _ => p.hasDerivAt y)
      have hd : p.derivative ≠ 0 := by
        intro e
        have c := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp e)
        exact hx ((congrArg (eval x) c).trans (eval_C.trans (eval_C.symm.trans
          ((congrArg (eval a) c).symm.trans p0))))
      right; right
      refine ⟨z,(roots_spec hd).mpr d,h z ?_⟩
      intro y hy he
      have ha' : a < y := (lt_min hax hz.1).trans_le hy.1
      have hb' : y < b := hy.2.trans_lt (max_lt hxb hz.2)
      have hy' := (roots_spec hn).mpr he
      rcases lt_trichotomy x y with lt|rfl|gt
      · exact hb'.not_ge (U.min'_le y (Finset.mem_filter.mpr ⟨hy',lt⟩))
      · exact hx he
      exact ha'.not_ge (V.le_max' y (Finset.mem_filter.mpr ⟨hy',gt⟩))
    right; left
    filter_upwards [eventually_le_atBot x] with y hy
    apply h
    rw [uIcc_of_ge hy]
    intro z hz he
    exact hv ⟨z,Finset.mem_filter.mpr ⟨(roots_spec hn).mpr he,
      hz.2.lt_of_ne fun e => hx (e ▸ he)⟩⟩
  left
  filter_upwards [eventually_ge_atTop x] with y hy
  apply h
  rw [uIcc_of_le hy]
  intro z hz he
  exact hu ⟨z,Finset.mem_filter.mpr ⟨(roots_spec hn).mpr he,
    hz.1.lt_of_ne fun e => hx (e.symm ▸ he)⟩⟩

/-- True asks for a zero. False asks for a positive value. -/
abbrev Clause (α : Type) := List (Bool × α)
abbrev DNF (α : Type) := List (Clause α)

def Holds {α : Type} (s : α → ℚ) (c : Clause α) :=
  ∀ r ∈ c, s r.2 = if r.1 then 0 else 1

def Sat {α : Type} (s : α → ℚ) (d : DNF α) := ∃ c ∈ d, Holds s c

def value (x : ℝ) (p : UP) := sg (p.eval x)

def eqs (c : Clause UP) : UP := (c.map fun r => if r.1 then r.2^2 else 0).sum
def pos (c : Clause UP) : UP := (c.map fun r => if r.1 then 1 else r.2).prod

theorem eval_eqs (c : Clause UP) (x : ℝ) :
    0 ≤ (eqs c).eval x ∧ ((eqs c).eval x = 0 ↔ ∀ p, (true,p) ∈ c → p.eval x = 0) := by
  induction c with
  | nil => simp [eqs]
  | cons a c ih =>
    obtain ⟨_|_,p⟩ := a
    · simpa [eqs] using ih
    rw [show eqs ((true,p)::c) = p^2 + eqs c by simp [eqs],eval_add,eval_pow,
      add_eq_zero_iff_of_nonneg (sq_nonneg _) ih.1,ih.2]
    exact ⟨add_nonneg (sq_nonneg _) ih.1,by simp [or_imp,forall_and]⟩

theorem eval_pos (c : Clause UP) (x : ℝ) :
    (pos c).eval x ≠ 0 ↔ ∀ p, (false,p) ∈ c → p.eval x ≠ 0 := by
  induction c with
  | nil => simp [pos]
  | cons a c ih =>
    obtain ⟨_|_,p⟩ := a
    · rw [show pos ((false,p)::c) = p * pos c by simp [pos],eval_mul,mul_ne_zero_iff,ih]
      simp [or_imp,forall_and]
    simpa [pos] using ih

theorem holds_iff (c : Clause UP) (x : ℝ) :
    Holds (value x) c ↔ (eqs c).eval x = 0 ∧ ∀ p, (false,p) ∈ c → 0 < p.eval x := by
  rw [(eval_eqs c x).2]
  constructor
  · intro h
    exact ⟨fun p hp => sg_eq_zero.mp (h (true,p) hp),fun p hp => sg_eq_one.mp (h (false,p) hp)⟩
  rintro ⟨a,b⟩ ⟨_|_,p⟩ hp
  · exact sg_pos (b p hp)
  rw [value,a p hp]
  simp

theorem tails {l : Filter ℝ} [l.NeBot] {s : UP → ℚ}
    (h : ∀ p, ∀ᶠ x in l, value x p = s p) (c : Clause UP) :
    (∀ᶠ x in l, Holds (value x) c) ↔ Holds s c := by
  constructor
  · intro b r hr
    obtain ⟨x,hx,e⟩ := (b.and (h r.2)).exists
    exact e.symm.trans (hx r hr)
  intro b
  exact ((eventually_all_finite (List.finite_toSet c) (p := fun r x => value x r.2 = s r.2)).mpr
    fun r _ => h r.2).mono fun _ a r hr => (a _ hr).trans (b _ hr)

theorem test (c : Clause UP) :
    (∃ x, Holds (value x) c) ↔ Holds high c ∨ Holds low c ∨
      (∃ x ∈ roots (eqs c), Holds (value x) c) ∨
      (∃ x ∈ roots (pos c).derivative, Holds (value x) c) := by
  rw [← tails (l := atTop) high_eq c,← tails (l := atBot) low_eq c]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨he,hp⟩ := (holds_iff c x).mp hx
    by_cases a : eqs c = 0
    · have b := (eval_pos c x).mpr (fun p h => (hp p h).ne')
      refine (sample b (fun y => Holds (value y) c) ?_).imp_right (Or.imp_right Or.inr)
      intro y hy
      exact (holds_iff c y).mpr ⟨by simp [a],fun p h =>
        between p (hp p h) fun z hz => (eval_pos c z).mp (hy z hz) _ h⟩
    exact .inr (.inr (.inl ⟨x,(roots_spec a).mpr he,hx⟩))
  rintro (h|h|⟨x,_,h⟩|⟨x,_,h⟩)
  · exact h.exists
  · exact h.exists
  · exact ⟨x,h⟩
  exact ⟨x,h⟩

end SwitchingUES.Supplement.QE
