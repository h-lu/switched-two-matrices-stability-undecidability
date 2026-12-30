module

public import SwitchingSupplement.Proof.DampingEnergy
public import SwitchingSupplement.Proof.Margin
public import SwitchingSupplement.Proof.Strict

/-! Dissipation, extraction, and lifting of lossless motions through the damped equations under arbitrary measurable laws. -/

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

theorem decode {x : ℝ → Vec (Full I O)} (h : Motion (damped S ω) v x)
    (n : x 0 ≠ 0) (a : ∀ t, 0 ≤ t → off (x t)) : S.works v := by
  have z : ∀ᵐ t ∂time, ∀ j, row S (v t) j (x t) = 0 := by
    filter_upwards [h.der,ae_time_pos] with t ht ht'
    intro j
    have d := ht (g j)
    rw [(a t ht'.le).damped_g] at d
    apply d.unique
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht'] with r hr using (a r hr.le).2.2 j
  have b := Body.vanish h.ac (.get aux) (z.mono fun _ d => d anchor) 0 le_rfl
  refine ⟨fun t => x t ∘ orig,⟨⟨fun _ => h.ac _,?_⟩,z.mono fun _ d j => d (site j)⟩,?_⟩
  · filter_upwards [h.der,ae_time_ge] with t ht ht'
    rw [← (a t ht').damped_orig (ω := ω)]
    exact fun i => ht (orig i)
  intro e
  apply n
  change x 0 ∘ orig = 0 at e
  rw [(a 0 le_rfl).recover b,e]
  ext i; cases i <;> rfl

omit [Fintype I] [Fintype O] in
theorem embed_ac {x : ℝ → Vec I} (h : Regular x) :
    Regular (fun t => (embed (x t) : Vec (Full I O))) := by
  rintro (i|_)
  · exact h i
  exact AC.zero

omit [Fintype I] [Fintype O] in
theorem embed_der {x : ℝ → Vec I} {t : ℝ} {y : Vec I} (h : DAt x y t) :
    DAt (fun r => (embed (x r) : Vec (Full I O))) (embed y) t := by
  rintro (i|_)
  · exact h i
  exact hasDerivAt_const _ _

omit [Fintype I] in
theorem lift {x : ℝ → Vec I} (h : S.silent v x) :
    Motion (damped S ω) v (fun t => embed (x t)) := by
  refine ⟨embed_ac h.1.ac,?_⟩
  filter_upwards [h.1.der,h.2] with t ht ht'
  rw [embed_action ht']
  exact embed_der ht

def quad (a : S.Balanced w u) (e : Full I O ≃ Fin n) : Quad n :=
  ⟨weight w u ∘ e.symm,fun _ => weight_range a _⟩

def damage (u : Vec O) (e : Full I O ≃ Fin n) (x : State n) := loss u (x ∘ e)

theorem dissipation (a : S.Balanced w u) (r : Represents e A (damped S ω)) :
    (quad a e).Dissipates A (damage u e) := by
  refine ⟨loss_cont.comp (show Continuous (fun x : State n => x ∘ e) by
    exact continuous_pi fun _ => continuous_apply _),fun _ => (loss_spec a.row _).1,?_⟩
  intro i x
  have b : A i = mix A (ends i) := by fin_cases i <;> norm_num [ends,mix]
  rw [b,Quad.dot,← e.sum_comp]
  simp only [quad,Function.comp_apply,Equiv.symm_apply_apply]
  change (∑ j, weight w u j * (x ∘ e) j * (((mix A (ends i)).mulVec x ∘ e) j)) = _
  rw [r]
  exact energy a _ _

omit [Fintype I] [Fintype O] in
theorem comp_ne {U V : Type} (f : U ≃ V) {x : Vec V} (h : x ≠ 0) : x ∘ f ≠ 0 := by
  intro e
  apply h
  ext i
  obtain ⟨j,rfl⟩ := f.surjective i
  exact congrFun e j

omit [Fintype I] [Fintype O] in
theorem embed_ne {x : Vec I} (h : x ≠ 0) : (embed x : Vec (Full I O)) ≠ 0 :=
  fun e => h (funext fun i => congrFun e (orig i))

theorem extract (a : S.Balanced w u) (r : Represents e A (damped S ω))
    (hb : Hull A B) (h : (quad a e).Lossless B) :
    ∃ v, Control v ∧ S.works v ∧ (Periodic B → Repeats v) := by
  obtain ⟨v,hv,hb',hp⟩ := selector hb
  obtain ⟨x,hx,ne,b⟩ := ((dissipation a r).lossless_iff hb).mp h
  exact ⟨v,hv,decode (r.motion hb' hx) (comp_ne e ne)
    (fun t ht => (loss_spec a.row _).2.mp (b t ht)),hp⟩

theorem signal (a : S.Balanced w u) (r : Represents e A (damped S ω)) (hv : Control v)
    (h : S.works v) : (quad a e).Lossless (mix A ∘ v) := by
  obtain ⟨x,hx,hne⟩ := h
  refine ((dissipation a r).lossless_iff (hull A hv)).mpr
    ⟨_,r.solves (lift hx),comp_ne _ (embed_ne hne),fun t _ => ?_⟩
  apply (loss_spec a.row _).2.mpr
  simpa [Function.comp_def] using (off_embed (O := O) (x t))

theorem classification [NeZero n] (a : S.Balanced w u) (r : Represents e A (damped S ω))
    (c : S.Circuit P) :
    (¬ UES A ↔ P) ∧ (∀ B, Hull A B → Periodic B →
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ Decay B C η) := by
  have d := (dissipation a r).contractive
  constructor
  · rw [Quad.ues_iff_no_contact d,not_not]
    constructor
    · rintro ⟨B,hb,k⟩
      obtain ⟨v,hv,h,_⟩ := extract a r hb k
      exact (c.decode v hv h).2
    intro hp
    obtain ⟨v,hv,h⟩ := c.encode hp
    exact ⟨_,hull A hv,signal a r hv h⟩
  intro B hb hp
  apply Quad.periodic_decay d hb hp
  intro k
  obtain ⟨v,hv,h,g⟩ := extract a r hb k
  exact (c.decode v hv h).1 (g hp)

end SwitchingUES.Supplement.Tag
