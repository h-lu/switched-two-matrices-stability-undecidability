module

public import SwitchingSupplement.Proof.Signs

/-! Telescoping the changes of polynomial sign across all real roots. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open Polynomial

theorem regular {p : UP} {x : ℝ} (h : p.eval x ≠ 0) :
    east p x = sg (p.eval x) ∧ west p x = sg (p.eval x) := by
  constructor
  · obtain ⟨y,a,b⟩ := ((east_eq p x).and ((neighborhood p x h).filter_mono nhdsWithin_le_nhds)).exists
    exact a.symm.trans b
  obtain ⟨y,a,b⟩ := ((west_eq p x).and ((neighborhood p x h).filter_mono nhdsWithin_le_nhds)).exists
  exact a.symm.trans b

theorem east_factor {q : UP} {x : ℝ} (h : q.eval x ≠ 0) (k : ℕ) :
    east ((X - C x)^k * q) x = sg (q.eval x) := by
  obtain ⟨y,e,a,b⟩ := ((east_eq ((X - C x)^k * q) x).and
    (Eventually.and (p := fun y => x < y) self_mem_nhdsWithin ((neighborhood q x h).filter_mono nhdsWithin_le_nhds))).exists
  rw [← e,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,sg_pos (sub_pos.mpr a),
    one_pow,one_mul,b]

theorem west_factor {q : UP} {x : ℝ} (h : q.eval x ≠ 0) (k : ℕ) :
    west ((X - C x)^k * q) x = (-1)^k * sg (q.eval x) := by
  obtain ⟨y,e,a,b⟩ := ((west_eq ((X - C x)^k * q) x).and
    (Eventually.and (p := fun y => y < x) self_mem_nhdsWithin ((neighborhood q x h).filter_mono nhdsWithin_le_nhds))).exists
  rw [← e,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sg_mul,sg_pow,sg_neg (sub_neg.mpr a),b]

theorem east_mul (p q : UP) (x : ℝ) : east (p*q) x = east p x * east q x := by
  obtain ⟨y,a,b,c⟩ := ((east_eq (p*q) x).and ((east_eq p x).and (east_eq q x))).exists
  rw [← a,eval_mul,sg_mul,b,c]

theorem west_mul (p q : UP) (x : ℝ) : west (p*q) x = west p x * west q x := by
  obtain ⟨y,a,b,c⟩ := ((west_eq (p*q) x).and ((west_eq p x).and (west_eq q x))).exists
  rw [← a,eval_mul,sg_mul,b,c]

theorem high_mul (p q : UP) : high (p*q) = high p * high q := by
  obtain ⟨y,a,b,c⟩ := ((high_eq (p*q)).and ((high_eq p).and (high_eq q))).exists
  rw [← a,eval_mul,sg_mul,b,c]

theorem low_mul (p q : UP) : low (p*q) = low p * low q := by
  obtain ⟨y,a,b,c⟩ := ((low_eq (p*q)).and ((low_eq p).and (low_eq q))).exists
  rw [← a,eval_mul,sg_mul,b,c]

@[simp] theorem delta_zero (x : ℝ) : delta 0 x = 0 := by
  obtain ⟨y,h⟩ := (east_eq 0 x).exists
  obtain ⟨z,g⟩ := (west_eq 0 x).exists
  rw [delta,← h,← g]
  simp

def tally (p : UP) (S : Finset ℝ) (x : ℝ) :=
  ∑ t ∈ S, if t ≤ x then delta p t else 0

theorem gap_near (S : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ S, (t < x → t < y) ∧ (x < t → y < t) := by
  rw [eventually_all_finset]
  intro t _
  rcases lt_trichotomy t x with h|h|h
  · filter_upwards [lt_mem_nhds h] with y hy
    exact ⟨fun _ => hy,fun e => (h.asymm e).elim⟩
  · simp [h]
  filter_upwards [gt_mem_nhds h] with y hy
  exact ⟨fun e => (h.asymm e).elim,fun _ => hy⟩

theorem telescope {S : Finset ℝ} (p : UP) (h : ∀ x ∉ S, p.eval x ≠ 0) :
    ∑ t ∈ S, delta p t = high p - low p := by
  let f := fun x => east p x - tally p S x
  have c : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [gap_near S x,eventually_nhdsWithin_iff.mp (west_eq p x),
      eventually_nhdsWithin_iff.mp (east_eq p x)] with y gap w e
    by_cases he : x = y
    · rw [he]
    have hy : y ∉ S := by
      intro m
      rcases Ne.lt_or_gt he with a | a
      · exact lt_irrefl _ ((gap y m).2 a)
      exact lt_irrefl _ ((gap y m).1 a)
    have u := (regular (h y hy)).1
    rcases Ne.lt_or_gt he with a | a
    · have r : tally p S x = tally p S y := by
        apply Finset.sum_congr rfl
        intro z hz
        have eq : z ≤ x ↔ z ≤ y := ⟨fun q => q.trans a.le,fun q =>
          le_of_not_gt fun i => q.not_gt ((gap z hz).2 i)⟩
        simp only [eq]
      exact congrArg₂ (· - ·) (u.trans (e a)) r.symm
    have r : tally p S x - tally p S y = delta p x := by
      rw [tally,tally,← Finset.sum_sub_distrib]
      calc
        _ = ∑ t ∈ S, if x = t then delta p t else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          rcases lt_trichotomy t x with b|b|b
          · simp [b.le,((gap t ht).1 b).le,b.ne']
          · subst t; simp [a.not_ge]
          simp [b.not_ge,(a.trans b).not_ge,b.ne]
        _ = _ := by
          rw [Finset.sum_ite_eq]
          split
          · rfl
          next z => rw [delta,(regular (h x z)).1,(regular (h x z)).2,sub_self]
    change east p y - tally p S y = east p x - tally p S x
    rw [u,w a]
    rw [delta] at r
    linarith
  obtain ⟨b,hb,eb⟩ := ((high_eq p).and ((eventually_all_finset S).mpr
    (fun x _ => eventually_gt_atTop x))).exists
  obtain ⟨a,ha,ea⟩ := ((low_eq p).and ((eventually_all_finset S).mpr
    (fun x _ => eventually_lt_atBot x))).exists
  have h1 : tally p S b = ∑ t ∈ S, delta p t :=
    Finset.sum_congr rfl fun t ht => by simp [(eb t ht).le]
  have h0 : tally p S a = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [(ea t ht).not_ge]
  have q := c.apply_eq_of_preconnectedSpace a b
  have ra := regular (h a fun h' => lt_irrefl _ (ea _ h'))
  have rb := regular (h b fun h' => lt_irrefl _ (eb _ h'))
  unfold f at q
  rw [ra.1,rb.1,ha,hb,h1,h0] at q
  linarith

end SwitchingUES.Supplement.QE
