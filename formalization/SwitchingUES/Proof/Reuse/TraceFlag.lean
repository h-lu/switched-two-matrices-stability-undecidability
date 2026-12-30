/- Copyright 2026 Haibo Lu. SPDX-License-Identifier: Apache-2.0
Adapted from Impulsive/BergerWang.lean. See proof-run/records/trace.tsv and proof-run/licenses/.
Local changes: narrowed imports and retained just the invariant flag and triangular estimates. -/
module
public import SwitchingUES.Proof.Reuse.Trace
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace ImpulsiveProof

/-! ### Algebraic invariant flags and trace-based boundedness (adapted from Palomar 000283 v1) -/

section AlgFlag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance of a submodule under a real subalgebra of continuous endomorphisms. -/
def AlgInv (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) (U : Submodule ℝ E) : Prop :=
  ∀ X ∈ 𝒜, ∀ x ∈ U, X x ∈ U

/-- A maximal invariant flag for a subalgebra `𝒜` on `E`. -/
structure AlgFlag (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) where
  r : ℕ
  V : ℕ → Submodule ℝ E
  first : V 0 = ⊥
  last : V r = ⊤
  strict : ∀ i < r, V i < V (i + 1)
  invariant : ∀ i ≤ r, AlgInv 𝒜 (V i)
  irreducible : ∀ i < r, ∀ W, AlgInv 𝒜 W → V i ≤ W → W ≤ V (i + 1) →
    W = V i ∨ W = V (i + 1)

/-- Grow a maximal `𝒜`-invariant flag above any invariant subspace `U`.
Adapted from `SwitchedDAE.chain_above` (Palomar 000283 v1, Apache-2.0). -/
lemma exists_alg_chain_above (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) (U : Submodule ℝ E)
    (hU : AlgInv 𝒜 U) :
    ∃ r : ℕ, ∃ V : ℕ → Submodule ℝ E,
      V 0 = U ∧ V r = ⊤ ∧ (∀ i < r, V i < V (i + 1)) ∧
      (∀ i ≤ r, AlgInv 𝒜 (V i)) ∧
      (∀ i < r, ∀ W, AlgInv 𝒜 W → V i ≤ W → W ≤ V (i + 1) →
        W = V i ∨ W = V (i + 1)) := by
  induction U using (wellFounded_gt (α := Submodule ℝ E)).induction with
  | h U ih =>
    by_cases he : U = ⊤
    · exact ⟨0, fun _ => U, rfl, he, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ => hU, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    have ht : AlgInv 𝒜 ⊤ := fun _ _ _ _ => trivial
    obtain ⟨V, ⟨hlt, hV⟩, hmin⟩ := wellFounded_lt.has_min
      {W | U < W ∧ AlgInv 𝒜 W} ⟨⊤, lt_top_iff_ne_top.mpr he, ht⟩
    obtain ⟨r, B, h₀, h₁, hs, hinv, hirr⟩ := ih V hlt hV
    let C : ℕ → Submodule ℝ E := fun n => Nat.casesOn n U B
    refine ⟨r + 1, C, rfl, h₁, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact show U < B 0 from h₀.symm ▸ hlt
      · exact hs i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      · exact hU
      · exact hinv i (Nat.le_of_succ_le_succ hi)
    · rintro (_ | i) hi
      · change ∀ W, AlgInv 𝒜 W → U ≤ W → W ≤ B 0 → W = U ∨ W = B 0
        rw [h₀]
        intro W hw hu hwv
        exact or_iff_not_imp_left.mpr fun hn =>
          hwv.eq_of_not_lt (hmin W ⟨lt_of_le_of_ne hu (Ne.symm hn), hw⟩)
      · exact hirr i (Nat.lt_of_succ_lt_succ hi)

lemma exists_alg_flag (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) : Nonempty (AlgFlag 𝒜) := by
  obtain ⟨r, V, h₀, h₁, hs, hinv, hirr⟩ :=
    exists_alg_chain_above 𝒜 ⊥ (fun X _ x hx => by
      have hx0 : x = 0 := hx
      simp [hx0])
  exact ⟨⟨r, V, h₀, h₁, hs, hinv, hirr⟩⟩

/-- Fitting decomposition yields nilpotency when a left ideal contains no nonzero idempotent.
Adapted from `SwitchedDAE.nilpotent_of_no_idempotent` (Palomar 000283 v1, Apache-2.0). -/
lemma alg_nilpotent_of_no_idempotent {R : Type} [Ring R] [Algebra ℝ R]
    [FiniteDimensional ℝ R] (z : R)
    (h : ∀ e : R, e * e = e → (∃ b, e = b * z) → e = 0) : IsNilpotent z := by
  let L := LinearMap.mulRight ℝ z
  have pow_eq (n : ℕ) (b : R) : (L ^ n) b = b * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]
      rfl
  obtain ⟨n, hc, hn⟩ :=
    (L.eventually_isCompl_ker_pow_range_pow.and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ LinearMap.ker (L ^ n) ⊔ LinearMap.range (L ^ n) by
      rw [hc.sup_eq_top]; trivial)
  rw [LinearMap.mem_ker, pow_eq] at hx
  obtain ⟨b, hb⟩ := hy
  rw [pow_eq] at hb
  have hxy : x * y = 0 := by
    refine Submodule.disjoint_def.mp hc.disjoint _ ?_ ?_
    · rw [LinearMap.mem_ker, pow_eq, show x * y = x - x * x by
          calc x * y = x * (x + y) - x * x := by rw [mul_add, add_sub_cancel_left]
               _ = _ := by rw [he, mul_one]]
      rw [sub_mul, mul_assoc, hx, mul_zero, sub_zero]
    · rw [← hb, ← mul_assoc]
      exact ⟨x * b, pow_eq n (x * b)⟩
  have hyy : y * y = y := by
    calc y * y = (x + y) * y - x * y := by rw [add_mul, add_sub_cancel_left]
         _ = y := by rw [he, one_mul, hxy, sub_zero]
  have hy0 : y = 0 := h y hyy ⟨b * z ^ (n - 1), by
    rw [← hb, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]⟩
  refine ⟨n, ?_⟩
  rw [hy0, add_zero] at he
  rwa [he, one_mul] at hx

/-- Trace radical vanishes on every irreducible factor of an `AlgFlag`.
Adapted from `SwitchedDAE.Flag.trace_kernel` (Palomar 000283 v1, Apache-2.0). -/
lemma AlgFlag.trace_kernel {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    (i : Fin F.r) {Z : E →L[ℝ] E} (hZ : Z ∈ 𝒜)
    (htr : ∀ Y ∈ 𝒜, SwitchedDAE.tr E (Y * Z) = 0)
    {x : E} (hx : x ∈ F.V (i.val + 1)) :
    Z x ∈ F.V i := by
  by_contra hnot
  have hnil : ∀ Y : 𝒜, IsNilpotent (Y.val * Z) := by
    intro Y
    let z : 𝒜 := Y * ⟨Z, hZ⟩
    have hz : IsNilpotent z := by
      refine alg_nilpotent_of_no_idempotent (R := 𝒜) z fun e he ⟨b, hb⟩ => ?_
      have he_val : e.val * e.val = e.val := congrArg Subtype.val he
      have htr_e : SwitchedDAE.tr E e.val = 0 := by
        have : e.val = (b.val * Y.val) * Z := by
          have := congrArg Subtype.val hb
          simpa [z, mul_assoc] using this
        rw [this]
        exact htr (b.val * Y.val) (𝒜.mul_mem b.property Y.property)
      exact Subtype.ext (SwitchedDAE.idempotent_trace_zero he_val htr_e)
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by simpa [z] using congrArg Subtype.val hk⟩
  let W : Submodule ℝ E := F.V i ⊔ Submodule.span ℝ {w | ∃ Y ∈ 𝒜, w = Y (Z x)}
  have hW_inv : AlgInv 𝒜 W := by
    intro A hA w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    refine Submodule.mem_sup.mpr ⟨A u, F.invariant i.val i.isLt.le A hA u hu, A v, ?_, (map_add A u v).symm⟩
    clear hw u hu
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact Submodule.subset_span ⟨A * Y, 𝒜.mul_mem hA hY, rfl⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  have hW_le : W ≤ F.V (i.val + 1) := by
    refine sup_le (F.strict i.val i.isLt).le ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact F.invariant (i.val + 1) i.isLt Y hY (Z x) (F.invariant (i.val + 1) i.isLt Z hZ x hx)
  have hW_ne : W ≠ F.V i := by
    intro heq
    have hmem : Z x ∈ W := Submodule.mem_sup_right (Submodule.subset_span ⟨1, 𝒜.one_mem, by simp⟩)
    rw [heq] at hmem
    exact hnot hmem
  have hW_eq : W = F.V (i.val + 1) :=
    (F.irreducible i.val i.isLt W hW_inv le_sup_left hW_le).resolve_left hW_ne
  have hxW : x ∈ W := hW_eq.symm ▸ hx
  rcases Submodule.mem_sup.mp hxW with ⟨u, hu, v, hv, hsum⟩
  have hspan_eq : Submodule.span ℝ {w | ∃ Y ∈ 𝒜, w = Y (Z x)} =
      {w | ∃ Y ∈ 𝒜, w = Y (Z x)} := by
    let O : Submodule ℝ E :=
      { carrier := {w | ∃ Y ∈ 𝒜, w = Y (Z x)}
        add_mem' := by
          rintro _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
          exact ⟨Y₁ + Y₂, 𝒜.add_mem hY₁ hY₂, rfl⟩
        zero_mem' := ⟨0, 𝒜.zero_mem, rfl⟩
        smul_mem' := by
          rintro c _ ⟨Y, hY, rfl⟩
          exact ⟨c • Y, 𝒜.smul_mem hY c, rfl⟩ }
    change (Submodule.span ℝ (O : Set E) : Set E) = (O : Set E)
    rw [Submodule.span_eq]
  have hv_mem : v ∈ {w | ∃ Y ∈ 𝒜, w = Y (Z x)} := by
    rw [← hspan_eq]; exact hv
  obtain ⟨Y, hY, rfl⟩ := hv_mem
  have hstep : ∀ k : ℕ, x - ((Y * Z) ^ k) x ∈ F.V i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : x - (Y * Z) x ∈ F.V i := by
        have : x - (Y * Z) x = u := by
          rw [mul_apply_eq_comp]
          conv_lhs => arg 1; rw [← hsum]
          exact add_sub_cancel_right u (Y (Z x))
        rwa [this]
      have h2 : (Y * Z) (x - ((Y * Z) ^ k) x) ∈ F.V i :=
        F.invariant i.val i.isLt.le (Y * Z) (𝒜.mul_mem hY hZ) _ ih
      have : x - ((Y * Z) ^ (k + 1)) x =
          (x - (Y * Z) x) + (Y * Z) (x - ((Y * Z) ^ k) x) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub]
        abel
      rw [this]
      exact (F.V i).add_mem h1 h2
  obtain ⟨k, hk⟩ := hnil ⟨Y, hY⟩
  have hfin := hstep k
  rw [hk] at hfin
  have hx_mem : x ∈ F.V i := by simpa using hfin
  exact hnot (F.invariant i.val i.isLt.le Z hZ x hx_mem)

end AlgFlag

section AlgFlagProofs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Direct-sum complement of `F.V i`, with projection vanishing on `F.V i`. -/
def AlgFlag.compProj {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r) : E →L[ℝ] E :=
  let hC := (Submodule.exists_isCompl (F.V i)).choose_spec
  let W := (Submodule.exists_isCompl (F.V i)).choose
  (W.subtype.comp (Submodule.projectionOnto W (F.V i) hC.symm)).toContinuousLinearMap

lemma AlgFlag.compProj_ker {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r)
    {x : E} (hx : x ∈ F.V i) : F.compProj i x = 0 := by
  simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Submodule.coe_subtype]
  have h := Submodule.projectionOnto_apply_right
    (Submodule.exists_isCompl (F.V i)).choose_spec.symm ⟨x, hx⟩
  simp [h]

lemma AlgFlag.compProj_diff {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r)
    {x : E} : x - F.compProj i x ∈ F.V i := by
  let hC := (Submodule.exists_isCompl (F.V i)).choose_spec
  let W := (Submodule.exists_isCompl (F.V i)).choose
  have hx : x ∈ F.V i ⊔ W := by rw [hC.sup_eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : F.compProj i u = 0 := by
    simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hC.symm ⟨u, hu⟩)
  have h2 : F.compProj i w = w := by
    simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC.symm ⟨w, hw⟩)
  rw [map_add, h1, h2, zero_add, add_sub_cancel_right]
  exact hu

lemma AlgFlag.trace_control_on {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    (i : Fin F.r) {s : Finset (E →L[ℝ] E)}
    (hs_span : Submodule.span ℝ (↑s : Set (E →L[ℝ] E)) = 𝒜.toSubmodule) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Z ∈ 𝒜, ∀ x ∈ F.V (i.val + 1),
      ‖F.compProj i (Z x)‖ ≤ K * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|) * ‖x‖ := by
  let T : 𝒜 →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x Y => SwitchedDAE.tr E (Y.val * x.val)
      map_add' := fun x y => by ext Y; simp [mul_add]
      map_smul' := fun r x => by ext Y; simp }
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let S := g.toContinuousLinearMap
  refine ⟨‖F.compProj i‖ * ‖S‖, by positivity, fun Z hZ x hx => ?_⟩
  let xz : 𝒜 := ⟨Z, hZ⟩
  let y : 𝒜 := g (T.rangeRestrict xz)
  have hTeq : T y = T xz := congrArg Subtype.val (DFunLike.congr_fun hg (T.rangeRestrict xz))
  have htr0 : ∀ Y ∈ 𝒜, SwitchedDAE.tr E (Y * (xz.val - y.val)) = 0 := by
    intro Y hY
    change Y ∈ 𝒜.toSubmodule at hY
    rw [← hs_span] at hY
    induction hY using Submodule.span_induction with
    | mem Y' hY' =>
      have := congrFun hTeq ⟨Y', hY'⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [mul_sub, map_sub, this, sub_self]
    | zero => simp
    | add Y₁ Y₂ _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
    | smul c Y₁ _ ih => simp [ih]
  have hmem : (Z - y.val) x ∈ F.V i :=
    F.trace_kernel i (𝒜.sub_mem hZ y.property) htr0 hx
  have hker : F.compProj i (Z x) = F.compProj i (y.val x) := by
    have := F.compProj_ker i hmem
    simp only [sub_apply, map_sub, sub_eq_zero] at this
    exact this
  have hnorm_T : ‖T.rangeRestrict xz‖ ≤ ∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)| := by
    change ‖T xz‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun Y => ?_
    change |SwitchedDAE.tr E (Y.val * Z)| ≤ _
    exact Finset.single_le_sum (f := fun Y' => |SwitchedDAE.tr E (Y' * Z)|)
      (fun Y' _ => abs_nonneg _) Y.property
  rw [hker]
  calc ‖F.compProj i (y.val x)‖
      ≤ ‖F.compProj i‖ * ‖y.val x‖ := (F.compProj i).le_opNorm _
    _ ≤ ‖F.compProj i‖ * (‖y.val‖ * ‖x‖) := by gcongr; exact y.val.le_opNorm x
    _ = ‖F.compProj i‖ * ‖y‖ * ‖x‖ := by change _ = ‖F.compProj i‖ * ‖y.val‖ * ‖x‖; ring
    _ ≤ ‖F.compProj i‖ * (‖S‖ * ‖T.rangeRestrict xz‖) * ‖x‖ := by
        gcongr; exact S.le_opNorm (T.rangeRestrict xz)
    _ ≤ ‖F.compProj i‖ * (‖S‖ * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|)) * ‖x‖ := by gcongr
    _ = (‖F.compProj i‖ * ‖S‖) * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|) * ‖x‖ := by ring

/-- Polynomial growth along an `AlgFlag` when single factors have norm `≤ H` and
all finite products have diagonal projections bounded by `K`.
Adapted from `SwitchedDAE.Flag.level_bound` (Palomar 000283 v1, Apache-2.0). -/
lemma AlgFlag.level_bound {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    {S : Set (E →L[ℝ] E)} {K H : ℝ} (hK1 : 1 ≤ K) (hH1 : 1 ≤ H)
    (hsub : S ⊆ 𝒜) (hH : ∀ M ∈ S, ‖M‖ ≤ H)
    (hdiag : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
      ∀ i : Fin F.r, ∀ x ∈ F.V (i.val + 1), ‖F.compProj i (l.prod x)‖ ≤ K * ‖x‖)
    (j : ℕ) (hj : j < F.r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
      ∀ x ∈ F.V (j + 1), ‖l.prod x‖ ≤ C * (1 + (l.length : ℝ)) ^ j * ‖x‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hprod_inv : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) → l.prod ∈ 𝒜 := by
    intro l hl
    induction l with
    | nil => exact 𝒜.one_mem
    | cons M l ih =>
      exact 𝒜.mul_mem (hsub (hl M List.mem_cons_self))
        (ih fun M' hM' => hl M' (List.mem_cons_of_mem _ hM'))
  induction j with
  | zero =>
    refine ⟨K, hK1, fun l hl x hx => ?_⟩
    let i : Fin F.r := ⟨0, hj⟩
    have hd : l.prod x - F.compProj i (l.prod x) ∈ F.V 0 := F.compProj_diff i
    rw [F.first, Submodule.mem_bot, sub_eq_zero] at hd
    rw [hd, pow_zero, mul_one]
    exact hdiag l hl i x hx
  | succ j ih =>
    obtain ⟨C, hC1, hlow⟩ := ih (by omega)
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    let i : Fin F.r := ⟨j + 1, hj⟩
    have hproj : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
        ∀ l₀ : List (E →L[ℝ] E), (∀ M ∈ l₀, M ∈ S) →
        ∀ x ∈ F.V (i.val + 1),
        ‖l.prod (F.compProj i (l₀.prod x))‖ ≤
          (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
      intro l hl l₀ hl₀ x hx
      induction l using List.reverseRecOn generalizing l₀ with
      | nil => simpa using hdiag l₀ hl₀ i x hx
      | append_singleton l M ih_l =>
        obtain ⟨hl', hM'⟩ := List.forall_mem_append.mp hl
        have hM_mem : M ∈ S := hM' M List.mem_cons_self
        have hprod_l₀ : l₀.prod x ∈ F.V (i.val + 1) :=
          F.invariant (i.val + 1) i.isLt _ (hprod_inv l₀ hl₀) x hx
        let z := M (F.compProj i (l₀.prod x)) - F.compProj i ((M * l₀.prod) x)
        have hz_mem : z ∈ F.V i.val := by
          have h1 := F.compProj_diff i (x := l₀.prod x)
          have h2 := F.compProj_diff i (x := M (l₀.prod x))
          have h1' : M (l₀.prod x - F.compProj i (l₀.prod x)) ∈ F.V i.val :=
            F.invariant i.val i.isLt.le M (hsub hM_mem) _ h1
          have := (F.V i.val).sub_mem h2 h1'
          rw [map_sub] at this
          simpa [z, sub_sub_sub_cancel_left] using this
        have hzn : ‖z‖ ≤ (H * K + K) * ‖x‖ := by
          rw [add_mul, mul_assoc]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · calc ‖M (F.compProj i (l₀.prod x))‖
                ≤ ‖M‖ * ‖F.compProj i (l₀.prod x)‖ := M.le_opNorm _
              _ ≤ H * (K * ‖x‖) := mul_le_mul (hH M hM_mem) (hdiag l₀ hl₀ i x hx)
                  (norm_nonneg _) hH0
          · simpa [List.prod_cons] using hdiag (M :: l₀) (by
              intro M₁ hM₁
              rcases List.mem_cons.mp hM₁ with rfl | hM₁
              · exact hM_mem
              · exact hl₀ M₁ hM₁) i x hx
        have hdz := (hlow l hl' z hz_mem).trans (mul_le_mul_of_nonneg_left hzn (by positivity))
        have hrec := ih_l hl' (M :: l₀) (by
          intro M₁ hM₁
          rcases List.mem_cons.mp hM₁ with rfl | hM₁
          · exact hM_mem
          · exact hl₀ M₁ hM₁)
        rw [List.prod_append, List.prod_singleton, mul_apply_eq_comp,
          show M (F.compProj i (l₀.prod x)) = z + F.compProj i ((M * l₀.prod) x) from
            (sub_add_cancel _ _).symm,
          map_add, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        calc ‖l.prod z + l.prod (F.compProj i ((M * l₀.prod) x))‖
            ≤ ‖l.prod z‖ + ‖l.prod (F.compProj i ((M * l₀.prod) x))‖ := norm_add_le _ _
          _ ≤ (K + ((l.length : ℝ) + 1) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
              have hrec' : ‖l.prod (F.compProj i ((M * l₀.prod) x))‖ ≤
                  (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
                simpa [List.prod_cons] using hrec
              linarith
          _ ≤ (K + ((l.length : ℝ) + 1) * (C * (1 + ((l.length : ℝ) + 1)) ^ j * (H * K + K))) * ‖x‖ := by
              gcongr; linarith
    refine ⟨K + C * (1 + K) + C * (H * K + K), by nlinarith [mul_nonneg hC0 hK0, mul_nonneg hH0 hK0],
      fun l hl x hx => ?_⟩
    have hsplit : l.prod x = l.prod (x - F.compProj i x) + l.prod (F.compProj i x) := by
      rw [← map_add, sub_add_cancel]
    have hdiff_n : ‖x - F.compProj i x‖ ≤ (1 + K) * ‖x‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (by simpa using hdiag [] (by simp) i x hx))
    have hpart1 := (hlow l hl _ (F.compProj_diff i)).trans
      (mul_le_mul_of_nonneg_left hdiff_n (by positivity))
    have hpart2 : ‖l.prod (F.compProj i x)‖ ≤
        (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
      simpa using hproj l hl [] (by simp) x hx
    rw [hsplit]
    calc ‖l.prod (x - F.compProj i x) + l.prod (F.compProj i x)‖
        ≤ ‖l.prod (x - F.compProj i x)‖ + ‖l.prod (F.compProj i x)‖ := norm_add_le _ _
      _ ≤ (C * (1 + (l.length : ℝ)) ^ j * (1 + K) + K +
            (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by linarith
      _ ≤ (K + C * (1 + K) + C * (H * K + K)) * (1 + (l.length : ℝ)) ^ (j + 1) * ‖x‖ := by
          have hp : 1 ≤ (1 + (l.length : ℝ)) ^ j := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) l.length])
          have hp' : (1 + (l.length : ℝ)) ^ (j + 1) = (1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ)) := pow_succ _ _
          have hlnn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg l.length
          rw [hp']
          have hcoef : C * (1 + (l.length : ℝ)) ^ j * (1 + K) + K +
              (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K)) ≤
              (K + C * (1 + K) + C * (H * K + K)) *
                ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
            have h1 : K ≤ K * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) :=
              le_mul_of_one_le_right hK0 (by nlinarith)
            have h2 : C * (1 + K) * (1 + (l.length : ℝ)) ^ j ≤
                C * (1 + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
              rw [← mul_assoc]
              exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC0 (by linarith)) (by positivity))
                (by linarith)
            have h3 : C * (H * K + K) * ((l.length : ℝ) * (1 + (l.length : ℝ)) ^ j) ≤
                C * (H * K + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
              have hc : 0 ≤ C * (H * K + K) := by positivity
              have hp_nn : 0 ≤ (1 + (l.length : ℝ)) ^ j := by positivity
              nlinarith
            have hK_le : K ≤ K * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := h1
            have h2' : C * (1 + K) * (1 + (l.length : ℝ)) ^ j ≤
                C * (1 + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := h2
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)


end AlgFlagProofs
end ImpulsiveProof
end
