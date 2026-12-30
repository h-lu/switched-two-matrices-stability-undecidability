module

public import SwitchingSupplement.Proof.Decode
public import SwitchingSupplement.Proof.ColumnEnergy
public import SwitchingSupplement.Proof.FiniteTest
public import SwitchingSupplement.Proof.Classify

/-! Finite zero-loss arcs in the prescribed diagonal norm and realization of the common dynamics. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


open Pencils Dynamics
open scoped Classical
variable {I O : Type} [Fintype I] [Fintype O]

variable {S : Body I O} {ω : Z O → ℚ} {w : Vec I} {u : Vec O}

variable {n : ℕ} {e : Full I O ≃ Fin n} {A : Family 2 n} {v : Law}
  {B : ℝ → Mat n ℝ} {P : Prop}

theorem length {g : Quad n} {loss : State n → ℝ} (h : g.Dissipates A loss)
    (hb : Hull A B) {T : ℝ} {x : ℝ → State n} (hx : Solves B x)
    (hz : ∀ t ∈ Icc (0:ℝ) T, loss (x t) = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    g.len (x t) = g.len (x 0) := by
  have d := g.energy_ac (hx.1 _ ht.1)
  obtain ⟨c,hc⟩ := d.const_of_ae_hasDerivAt_zero (by
    rw [uIcc_of_le ht.1]
    filter_upwards [ae_time.mp (h.derivative hb hx)] with r hr
    intro h'
    simpa only [hz _ ⟨h'.1,h'.2.trans ht.2⟩,neg_zero,mul_zero] using hr h'.1)
  exact congrArg Real.sqrt ((hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm)

def packed (e : Full I O ≃ Fin n) (x : Vec I) := embed x ∘ e.symm

omit [Fintype I] in
theorem prefix_eq [NeZero n] (r : Represents e A (damped S ω)) (hv : Control v)
    {T : ℝ} {x : ℝ → Vec I} (h : S.Partial v x (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (flow (mix A ∘ v) t).mulVec (packed e (x 0)) = packed e (x t) := by
  have ac : Regular (fun t => packed e (x t)) := fun _ => embed_ac h.motion.ac _
  symm
  apply (hull_cap (hull A hv)).unique ht.1 (ac.ac _ ht.1)
  filter_upwards [ae_time.mp h.motion.der] with z hz
  intro b
  have a : ((mix A ∘ v) z).mulVec (packed e (x z)) =
      packed e (S.K (v z) (x z)) := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    have q := congrFun (r (v z) (packed e (x z))) j
    have d : packed e (x z) ∘ e = embed (x z) := funext fun l => by simp [packed]
    rw [d,embed_action (h.shows z ⟨b.1,b.2.trans ht.2⟩)] at q
    simpa only [packed,Function.comp_apply,Equiv.symm_apply_apply] using q
  rw [a]
  apply DAt.deriv
  intro i
  exact embed_der (hz b.1) (e.symm i)

theorem arc [NeZero n] (a : S.Balanced w u) (r : Represents e A (damped S ω))
    (hv : Control v) {T : ℝ} {x : ℝ → Vec I} (h : S.Partial v x (Icc 0 T)) :
    ∃ y, (quad a e).len y = 1 ∧ ∀ t ∈ Icc 0 T, (quad a e).len
      ((flow (mix A ∘ v) t).mulVec y) = 1 := by
  let y := packed e (x 0)
  let g := quad a e
  have ne : y ≠ 0 := comp_ne e.symm (embed_ne h.ne)
  have pos := g.positive ne
  have hb := hull A hv
  have c := hull_cap hb
  have z (t : ℝ) (ht : t ∈ Icc 0 T) : damage u e ((flow (mix A ∘ v) t).mulVec y) = 0 := by
    unfold y
    rw [prefix_eq r hv h ht]
    apply (loss_spec a.row _).2.mpr
    simpa [packed,Function.comp_def] using off_embed (O := O) (x t)
  refine ⟨(g.len y)⁻¹ • y,?_,fun t ht => ?_⟩
  · rw [g.smul,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have he := length (dissipation a r) hb (c.solves y) z ht
  rw [c.flow_zero,Matrix.one_mulVec] at he
  rw [Matrix.mulVec_smul,g.smul,he,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']

theorem realize {p : ℕ} {M : Pair p} {K : Set (Point p)}
    {D : Point p → Body I O} (e : Full I O ≃ Fin M.order)
    (a : ∀ s ∈ cube p, ∃ w u, (D s).Balanced w u)
    (r : ∀ s, Represents e (M.eval s) (damped (D s) ω))
    (c : ∀ s ∈ cube p, (D s).Circuit (s ∈ K)) : Realizes M K := by
  let : NeZero M.order := ⟨M.positive.ne'⟩
  apply realize_of_bounds
  · intro s hs
    obtain ⟨w,u,b⟩ := a s hs
    exact (classification b (r s) (c s hs)).1
  · refine ⟨2,by norm_num,fun s hs B hb t ht => ?_⟩
    obtain ⟨w,u,b⟩ := a s hs
    have g := shift_hull hb ht
    exact ⟨_,(hull_cap g).transition,fun _ h => (dissipation b (r s)).contractive.bound g h⟩
  intro s hs
  obtain ⟨w,u,b⟩ := a s hs
  exact (classification b (r s) (c s hs)).2

theorem norms [NeZero n] (a : S.Balanced w u) (r : Represents e A (damped S ω))
    (c : S.Circuit P) :
    Nonincreasing A (diagonalNorm (weight w u ∘ e.symm)) ∧
      StrictOnIntervals A (diagonalNorm (weight w u ∘ e.symm)) :=
  ⟨(dissipation a r).contractive,Strict.of_periodic (dissipation a r) (classification a r c).2⟩

end SwitchingUES.Supplement.Tag
