module

public import SwitchingSupplement.Proof.Sparse
public import SwitchingSupplement.Proof.Degree

/-! Literal equality of the one-parameter master and the line table. The quadratic norm includes every damped plane in its own weight group. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils Dynamics Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

variable (S : Detector 1 I J O) (e : Layout 1 I J O n) (ω : Z (Out 1 J O) → ℚ)

def mark (i : All 1 I J O) : ℝ := weight (weights (0 : Point 1)) (weights (0 : Point 1)) i

def line : Line where
  order := n
  positive := order e
  first := (pair S e ω 1).first
  template := (pair S e ω 1).second.map Aff.bias
  row := e (address 0)
  col := e common
  offDiag := fun h => by cases e.injective h
  Y := Finset.univ.filter (fun i => mark (e.symm i) = 0)
  rowY := by simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]; rfl
  colX := by simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]; exact one_ne_zero

omit [Fintype I] [Fintype J] [Fintype O] in
theorem tagged (s : ℝ) (i : All 1 I J O) :
    (if mark i = 0 then (1+s)⁻¹ else 1) =
    weight (weights (wt 1 (Slabs.single s))) (weights (wt 1 (Slabs.single s))) i := by
  have e (i : Fin 1) : wt 1 (Slabs.single s) i = (1+s)⁻¹ := by simp [wt,κ,Slabs.single]
  rcases i with (_|_)|_|_|⟨_|_|(_|_),_⟩ <;> simp [mark,weight,weights,mass,e]

theorem metric (s : ℝ) :
    (line S e ω).weight s =
      weight (weights (wt 1 (Slabs.single s))) (weights (wt 1 (Slabs.single s))) ∘ e.symm := by
  funext i
  have b : i ∈ (line S e ω).Y ↔ mark (e.symm i) = 0 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  unfold Line.weight
  exact (if_congr b rfl rfl).trans (tagged s (e.symm i))

theorem norm_eq (s : ℝ) :
    (line S e ω).normAt s =
      diagonalNorm (weight (weights (wt 1 (Slabs.single s)))
        (weights (wt 1 (Slabs.single s))) ∘ e.symm) := by
  unfold Line.normAt diagonalNorm
  rw [metric]
  rfl

theorem one_entry (l : Aff 1 ℚ) (h : ∀ s : Point 1, l.eval s = -(κ 1 s 0)/2) :
    l = ⟨-1/2,fun _ => -1/2⟩ := by
  rcases l with ⟨b,m⟩
  have a := h 0
  have c := h 1
  norm_num [Aff.eval,κ] at a c
  have eb : b = -1/2 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith
  have em : m = fun _ => -1/2 := by
    funext i
    rw [Subsingleton.elim i 0]
    have e : (m 0:ℝ) = -1/2 := by linarith
    exact_mod_cast e
  rw [eb,em]

theorem same_second : (pair S e ω 1).second = (lineTable (line S e ω)).second := by
  let M := pair S e ω 1
  ext i j
  let L := line S e ω
  change M.second i j = if (show Fin L.order from i) = L.row ∧ (show Fin L.order from j) = L.col then
    ⟨-1/2,fun _ => -1/2⟩ else ⟨L.template i j,fun _ => 0⟩
  split
  · rename_i q
    change i = e (address 0) ∧ j = e common at q
    obtain ⟨rfl,rfl⟩ := q
    exact one_entry _ fun s => variable_entry S e ω 1 s 0
  rename_i q
  have b : ¬ Varies M i j := by
    intro z
    obtain ⟨g,l,u⟩ := (sparse S e ω i j).mp z
    rw [Subsingleton.elim l 0] at u
    exact q ⟨u.symm,g⟩
  rw [M.varies_iff] at b
  push Not at b
  exact (show M.second i j = ⟨(M.second i j).bias,(M.second i j).slope⟩ from rfl).trans
    (congrArg (Aff.mk _) (funext b))

theorem identity : pair S e ω 1 = lineTable (line S e ω) :=
  congrArg (Pair.mk n (order e) (pair S e ω 1).first) (same_second S e ω)

theorem specialize (s : ℝ) :
    (line S e ω).pair s = (pair S e ω 1).eval (Slabs.single s) := by
  have q := line_eval (line S e ω) (Slabs.single s)
  exact q.symm.trans (by
    funext i
    ext j k
    fin_cases i
    · rfl
    change ((lineTable (line S e ω)).second j k).eval _ = _
    have g := same_second S e ω
    exact (congrArg (fun a : Mat n (Aff 1 ℚ) => (a j k).eval (Slabs.single s)) g).symm)


theorem line_norms {K : Set (Point 1)} (he : S.Exact K) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Nonincreasing ((line S e ω).pair s) ((line S e ω).normAt s) ∧
    StrictOnIntervals ((line S e ω).pair s) ((line S e ω).normAt s) := by
  let : NeZero (line S e ω).order := ⟨(order e).ne'⟩
  rw [specialize,norm_eq]
  exact Tag.norms (balanced S (by norm_num) (Slabs.mem_single hs)) (rep S e ω 1 _)
    (circuit he one_ne_zero)

theorem line_of (he : S.Exact (universalClosed 0)) : LineOfA (line S e ω) := by
  apply sharedLine _ (fun _ hs => (line_norms S e ω he _ hs).1)
  rw [← identity]
  exact realizes e ω 1 he (by norm_num)

theorem line_arc {q : ℚ} (hq : InteriorDyadic q) {N : ℕ} {v : Law}
    (hv : Control v) {x : ℝ → Vec I}
    (h : S.Track v x (Slabs.single q) (Icc (0:ℝ) (N:ℝ))) :
    Cutoff.Arc (line S e ω) q N := by
  let : NeZero n := ⟨(order e).ne'⟩
  have a := balanced S (ξ := 1) (by norm_num) (Slabs.mem_single (Cutoff.unitInterval hq))
  obtain ⟨y,hy,ht⟩ := Tag.arc a (rep S e ω 1 _) hv (partial_lift h one_ne_zero)
  unfold Cutoff.Arc
  rw [specialize,norm_eq]
  exact ⟨_,Dynamics.hull _ hv,y,hy,ht⟩

theorem cutoff (H : Lift.Design) {n : ℕ}
    (e : Layout 1 (H.I 0) (H.J 0) (H.O 0) n) (ω : Z (Out 1 (H.J 0) (H.O 0)) → ℚ) :
    ∃ L : Line, pair (H.detector 0) e ω 1 = lineTable L ∧ LineOfA L ∧
      (∀ s ∈ Icc (0:ℝ) 1, StrictOnIntervals (L.pair s) (L.normAt s)) ∧
      NoUpperBound L (horizons L) ∧ NoUpperBound L (degrees L) ∧ NoGapBound L := by
  have h := line_of (H.detector 0) e ω (H.spec 0)
  refine ⟨_,identity _ _ _,h,fun _ hs => (line_norms _ e ω (H.spec 0) _ hs).2,?_,
    Cutoff.noDegree h,Cutoff.noGap h⟩
  apply Lift.horizon H h
  intro c N v hv x hx
  exact line_arc _ e ω (h.2.2.1.2.2 (c,0)).1 hv hx

end SwitchingUES.Supplement.Column
