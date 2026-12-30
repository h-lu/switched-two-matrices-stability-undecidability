module

public import SwitchingUES.Proof.Oscillation

/-! Local statements for arbitrary measurable laws. Continuous identities always extend from local a.e. equality. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


variable {t : ℝ}

def near (t : ℝ) := 𝓝 t ⊓ ae (volume : Measure ℝ)

theorem localize {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, P s) : ∀ᶠ s in near t, P s :=
  h.filter_mono inf_le_left

theorem near_ae {P : ℝ → Prop} (h : ∀ᵐ s, P s) : ∀ᶠ s in near t, P s :=
  h.filter_mono inf_le_right

theorem near_time {P : ℝ → Prop} (ht : 0 < t) (h : ∀ᵐ s ∂time, P s) : ∀ᶠ s in near t, P s := by
  filter_upwards [localize (lt_mem_nhds ht),
    near_ae ((ae_restrict_iff' measurableSet_Ici).mp h)] with s hs he using he hs.le

instance near_nonempty (t : ℝ) : (near t).NeBot := by
  apply inf_neBot_iff.mpr
  intro s hs u hu
  obtain ⟨o,hos,ho,ht⟩ := mem_nhds_iff.mp hs
  by_contra hn
  have e : o ⊆ uᶜ := fun x hx h => hn ⟨x,hos hx,h⟩
  exact (ho.measure_pos volume ⟨_,ht⟩).ne' (measure_mono_null e (mem_ae_iff.mp hu))

theorem near_open {P : ℝ → Prop} (h : ∀ᶠ s in near t, P s) :
    ∀ᶠ u in 𝓝 t, ∀ᶠ s in near u, P s := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_inf_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ r in 𝓝 t, r ∈ a from ha)] with u hu
  change {s | P s} ∈ near u
  rw [e]
  exact inter_mem (localize hu) (near_ae hb)

theorem near_eq {E : Type} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) (e : f =ᶠ[near t] g) :
    f t = g t :=
  tendsto_nhds_unique ((hf.tendsto.mono_left (show near t ≤ 𝓝 t from inf_le_left)).congr' e)
    (hg.tendsto.mono_left inf_le_left)

theorem series_eq {f g : Series} (h : ∀ᶠ s in near t, ev s f = ev s g) : f = g := by
  apply sub_eq_zero.mp
  apply ev_unique (t := t)
  filter_upwards [near_open h] with s hs
  rw [map_sub,near_eq (cont_ev f).continuousAt (cont_ev g).continuousAt hs,sub_self]

def adj : Series →+* Series := (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ)).comp rev.toRingHom

@[simp] theorem coeff_adj (f : Series) (j : ℤ) : (adj f).coeff j = conj (f.coeff (-j)) := by
  rw [adj,RingHom.comp_apply,AddMonoidAlgebra.coeff_mapRingHom]
  exact congrArg _ (rev_coeff f _)

@[simp] theorem adj_mono (i : ℤ) (c : ℂ) : adj (mono i c) = mono (-i) (conj c) := by
  apply LaurentPolynomial.ext
  intro j
  by_cases h : -i = j
  · subst j; simp
  simp [h,(not_congr neg_eq_iff_eq_neg).mp h]

@[simp] theorem ev_adj (t : ℝ) (f : Series) : ev t (adj f) = conj (ev t f) := by
  induction f using mono_induct with
  | hs j c => simp [← Complex.exp_conj,freq]
  | ha p q hp hq => simp [hp,hq]

@[simp] theorem adj_adj (f : Series) : adj (adj f) = f := by
  apply LaurentPolynomial.ext
  intro j
  simp

theorem Low.top_adj {f : Series} {i : ℤ} (h : Low f i) : Top (adj f) (-i) :=
  fun j hj => by simp [h _ (by omega : -j < i)]

end SwitchingUES.Waves
