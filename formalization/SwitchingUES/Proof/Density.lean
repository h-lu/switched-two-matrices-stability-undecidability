module

public import SwitchingUES.Proof.Primitives
public import SwitchingUES.Proof.Grid
public import SwitchingUES.Proof.Partitions
public import Mathlib.Tactic.FinCases

/-! Approximating any two-mode hull transition by a single finite succession of listed holds. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

open Real (exp)

theorem segment_two (A : Family 2 n) :
    convexHull ℝ (range A) = (fun u : ℝ => (1-u) • A 0 + u • A 1) '' Icc 0 1 := by
  have e : range A = {A 0,A 1} := by
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
  rw [e,convexHull_pair,segment_eq_image]

theorem prim_splice (hb : Listed A B) (hd : Listed A D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    prim (splice B D s) (s+t) = prim B s + prim D t := by
  have h := listed_cap (splice_listed hb hd s)
  have f : prim (splice B D s) s = prim B s := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hs]
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ s from by simp [ae_iff] ] with x hx
    exact fun h' => ite_eq_left (h'.2.lt_of_ne hx)
  have g : prim (shift (splice B D s) s) t = prim D t := by
    apply intervalIntegral.integral_congr_ae
    exact ae_length (shift_splice B D s) le_rfl ht
  exact sub_eq_iff_eq_add'.mp (by rw [← f,h.prim_shift hs ht,g])

variable {P : Family 2 n}

theorem drift_tiled (hb : Hull P B) (ht : 0 < t) :
    ∃ D, Listed P D ∧ Tiled P D t ∧ drift B t = drift D t := by
  obtain ⟨M,hm,he⟩ := drift_hull hb ht
  rw [segment_two] at hm
  obtain ⟨u,hu,rfl⟩ := hm
  have ha : 0 ≤ t*(1-u) := mul_nonneg ht.le (sub_nonneg.mpr hu.2)
  have hc : 0 ≤ t*u := mul_nonneg ht.le hu.1
  have e : t*(1-u)+t*u = t := by ring
  let F := splice (fun _ => P 0) (fun _ => P 1) (t*(1-u))
  refine ⟨F,splice_listed (listed_const P 0) (listed_const P 1) _,?_,?_⟩
  · exact e ▸ tiled_splice (tiled_single P 0 ha) (tiled_single P 1 hc)
  rw [he,step]
  change _ = 1 + prim F t
  have eq := prim_splice (listed_const P 0) (listed_const P 1) ha hc
  rw [e] at eq
  rw [eq,prim,prim,intervalIntegral.integral_const,intervalIntegral.integral_const,
    sub_zero,sub_zero,smul_add,smul_smul,smul_smul]

variable [NeZero n]

theorem cell_density (hb : Hull P B) (ht : 0 < t) :
    ∃ D, Listed P D ∧ Tiled P D t ∧
      ‖flow B t - flow D t‖ ≤ 2 * ((cap P*t)^2 * exp (cap P*t)) := by
  obtain ⟨D,hd,hT,e⟩ := drift_tiled hb ht
  refine ⟨D,hd,hT,?_⟩
  have h := (hull_cap hb).euler ht.le
  rw [e] at h
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub (flow B t) (drift D t) (flow D t)).trans ?_
  rw [norm_sub_rev (drift D t)]
  exact add_le_add h ((listed_cap hd).euler ht.le)

theorem tiled_density (hb : Hull P B) (ht : 0 < t) (k : ℕ) :
    ∃ D, Listed P D ∧ Tiled P D (k*t) ∧
      ‖flow B (k*t) - flow D (k*t)‖ ≤ 2 * gridError (cap P) t k := by
  have hc := hull_cap hb
  induction k with
  | zero =>
    refine ⟨_,listed_const P 0,by simpa using tiled_nil P (fun _ => P 0),?_⟩
    simp [hc.flow_zero,(listed_cap (listed_const P 0)).flow_zero,gridError]
  | succ k ih =>
    have hkt : 0 ≤ (k:ℝ)*t := by positivity
    obtain ⟨D,hd,td,e⟩ := ih
    obtain ⟨X,hx,tx,f⟩ := cell_density (shift_hull hb hkt) ht
    refine ⟨_,splice_listed hd hx (k*t),?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact tiled_splice td tx
    rw [Nat.cast_succ,add_mul,one_mul,hc.cocycle hkt ht.le,flow_splice hd hx hkt ht.le]
    have eq (a b c d : Mat n ℝ) : a*b - c*d = (a-c)*b + c*(b-d) := by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]
    rw [eq]
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul f (hc.flow_norm hkt) (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul ((listed_cap hx).flow_norm ht.le) e (norm_nonneg _)
        (Real.exp_pos _).le))) ?_)
    rw [gridError,gridError,Nat.cast_succ,
      show cap P*(((k:ℝ)+1)*t) = cap P*t+cap P*(k*t) by ring,Real.exp_add]
    exact le_of_eq (by ring)

theorem density (hb : Hull P B) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, Listed P D ∧ Tiled P D T ∧ ‖flow B T - flow D T‖ ≤ ε := by
  let c := 2 * (cap P*T)^2 * exp (cap P*T)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (c/ε))
  have hk' : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  have e := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
  obtain ⟨D,hd,td,u⟩ := tiled_density hb (div_pos hT hk') k
  have h : 2 * gridError (cap P) (T/k) k = c/k := by
    rw [gridError,mul_div_cancel₀ _ hk'.ne']
    unfold c
    field_simp
  rw [h,mul_div_cancel₀ _ hk'.ne'] at u
  rw [mul_div_cancel₀ _ hk'.ne'] at td
  exact ⟨D,hd,td,u.trans ((div_le_iff₀' hk').mpr e.le)⟩

end SwitchingUES
