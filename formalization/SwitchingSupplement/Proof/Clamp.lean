module

public import SwitchingSupplement.Proof.LieRows
public import SwitchingSupplement.Proof.Sparse

/-! Stabilizing the zero-scaling limit on the full space by damping only its detached coordinate. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Dynamics Pencils

variable {n : ℕ} {A : Family 2 n} {k : Fin n} {g : Quad n} {loss : State n → ℝ}

def clamp (k : Fin n) (A : Family 2 n) : Family 2 n :=
  fun i => A i - Tag.E k k

structure Splits (k : Fin n) (A : Family 2 n) : Prop where
  row : ∀ j l, A j k l = 0
  col : ∀ j l, A j l k = 0
  stable : UES (clamp k A)

theorem diag_apply (k : Fin n) (x : State n) :
    (Tag.E k k).mulVec x = x k • pin k := by
  rw [Tag.E,Matrix.vecMulVec_mulVec,Tag.pin_dot]
  ext i; simp [mul_comm]

theorem clamp_apply (k : Fin n) (A : Family 2 n) (r : ℝ) (x : State n) :
    (mix (clamp k A) r).mulVec x = (mix A r).mulVec x - x k • pin k := by
  have e : mix (clamp k A) r = mix A r - Tag.E k k := by
    simp only [mix,clamp,smul_sub,sub_add_sub_comm]
    rw [← add_smul,sub_add_cancel,one_smul]
  rw [e,Matrix.sub_mulVec,diag_apply]

theorem clamp_loss (a : g.Dissipates A loss) (k : Fin n) :
    g.Dissipates (clamp k A) (fun x => loss x + g.w k * (x k)^2) := by
  refine ⟨a.cont.add (continuous_const.mul ((continuous_apply k).pow 2)),
    fun x => add_nonneg (a.nn _) (mul_nonneg (g.pos _).le (sq_nonneg _)),?_⟩
  intro i x
  rw [clamp,Matrix.sub_mulVec,diag_apply]
  have e := a.identity i x
  simp only [Quad.dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib] at e ⊢
  rw [e]
  simp [pin,mul_ite]; ring

theorem clamp_stable [NeZero n] (d : g.Dissipates A loss)
    (h : ∀ v, Control v → ∀ x, Solves (mix A ∘ v) x →
      (∀ t, 0 ≤ t → loss (x t) = 0) → x 0 k = 0 → x 0 = 0) : UES (clamp k A) := by
  have a := clamp_loss d k
  rw [Quad.ues_iff_no_contact a.contractive]
  rintro ⟨B,hb,z⟩
  obtain ⟨v,hv,e,_⟩ := selector hb
  obtain ⟨x,u,b,c⟩ := (a.lossless_iff hb).mp z
  have r (t : ℝ) (ht : 0 ≤ t) : loss (x t) = 0 ∧ x t k = 0 := by
    have q := (add_eq_zero_iff_of_nonneg (d.nn _) (mul_nonneg (g.pos k).le (sq_nonneg _))).mp (c t ht)
    exact ⟨q.1,sq_eq_zero_iff.mp ((mul_eq_zero.mp q.2).resolve_left (g.pos k).ne')⟩
  apply b
  refine h _ hv _ ⟨u.1,?_⟩ (fun t ht => (r t ht).1) (r 0 le_rfl).2
  filter_upwards [u.2,e,ae_time_ge] with t ht he h0
  rw [he,Function.comp_apply,clamp_apply,(r t h0).2,zero_smul,sub_zero] at ht
  exact ht

open Tag
variable {I O : Type} [Fintype I] [Fintype O] {S : Body I O} {ω : Z O → ℚ}
  {w : Vec I} {u : Vec O} {e : Full I O ≃ Fin n}

theorem clamp_tag [NeZero n] (a : S.Balanced w u) (r : Represents e A (damped S ω))
    {l : I} (h : ∀ v, Control v → ∀ y, S.silent v y → y 0 l = 0 → y 0 = 0) :
    UES (clamp (e (orig l)) A) := by
  apply clamp_stable (dissipation a r)
  intro v hv x hx z b
  let y (t : ℝ) := x t ∘ e
  have m : Motion (damped S ω) v y := r.motion EventuallyEq.rfl hx
  have f (t : ℝ) (ht : 0 ≤ t) : off (y t) := (loss_spec a.row _).2.mp (z t ht)
  have c : ∀ᵐ t ∂time, ∀ j, row S (v t) j (y t) = 0 := by
    filter_upwards [m.der,ae_time_pos] with t ht ht'
    intro j
    have d := ht (g j)
    rw [(f t ht'.le).damped_g] at d
    apply d.unique
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'] with q hq using (f q hq.le).2.2 j
  have j := Body.vanish m.ac (.get aux) (c.mono fun _ d => d anchor) 0 le_rfl
  have q : y 0 ∘ orig = 0 := by
    refine h v hv (fun t => y t ∘ orig) ⟨⟨fun _ => m.ac _,?_⟩,c.mono fun _ d o => d (site o)⟩ b
    filter_upwards [m.der,ae_time_ge] with t ht ht'
    rw [← (f t ht').damped_orig (ω := ω)]
    exact fun i => ht (orig i)
  by_contra ne
  apply comp_ne e ne
  change y 0 = 0
  rw [(f 0 le_rfl).recover j,q]
  ext i; cases i <;> rfl

end SwitchingUES.Supplement.Positive
