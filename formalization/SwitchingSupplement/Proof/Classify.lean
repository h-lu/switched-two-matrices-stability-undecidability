module

public import SwitchingSupplement.Proof.Substitute
public import SwitchingSupplement.Proof.Horizon

/-! Both class equalities from any master, and Theorem A on the very same line. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


variable {p : ℕ} {P : Pair p}

theorem Realizes.regions {e : ℕ} (h : Realizes P (closedAt p e)) :
    ZeroRegion (closedAt p e) ∧ StableRegion (printedOpen p e) := by
  constructor
  · refine ⟨2,P.order,by decide,P.positive,P.toTable,?_⟩
    ext s
    change (s ∈ cube p ∧ s ∉ printedOpen p e) ↔ s ∈ cube p ∧ HasExponent (atPoint P.toTable s) 0
    rw [P.table_eval s]
    refine and_congr_right fun hs => ?_
    obtain ⟨r,hr,_,hz,_⟩ := h.1 s hs
    rw [hr.zero_iff,hz,closedAt,Set.mem_sdiff,and_iff_right hs]
  refine ⟨2,P.order,by decide,P.positive,P.toTable,?_⟩
  ext s
  change s ∈ printedOpen p e ↔ s ∈ cube p ∧ UES (atPoint P.toTable s)
  rw [P.table_eval s]
  constructor
  · intro hu
    obtain ⟨r,_,hle,hz,hn⟩ := h.1 s hu.1
    exact ⟨hu.1,hn.mpr (hle.lt_of_ne fun hr => (hz.mp hr).2 hu)⟩
  rintro ⟨hs,hstable⟩
  obtain ⟨r,_,hle,hz,hn⟩ := h.1 s hs
  by_contra hu
  exact (hn.mp hstable).ne (hz.mpr ⟨hs,hu⟩)

theorem Effective.classes {U : Masters} {version : ∀ {p : ℕ}, Pair p → Prop}
    (h : Effective U version) (p : ℕ) (hp : 1 ≤ p) :
    (∀ K : Set (Point p), ZeroRegion K ↔ ∃ e, K = closedAt p e) ∧
    (∀ V : Set (Point p), StableRegion V ↔ ∃ e, V = printedOpen p e) := by
  obtain _|d := p
  · omega
  have suff (e : ℕ) := ((h.2.2 d).2.2 e).2.1.regions
  constructor
  · intro K
    constructor
    · rintro ⟨m,n,hm,hn,A,rfl⟩
      let : NeZero m := ⟨hm.ne'⟩
      let : NeZero n := ⟨hn.ne'⟩
      exact (Regions.printed A).2
    rintro ⟨e,rfl⟩
    exact (suff e).1
  intro V
  constructor
  · rintro ⟨m,n,hm,hn,A,rfl⟩
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero n := ⟨hn.ne'⟩
    exact (Regions.printed A).1
  rintro ⟨e,rfl⟩
  exact (suff e).2

theorem line_eval (L : Line) (s : Point 1) : (lineTable L).eval s = L.pair (s 0) := by
  funext i
  by_cases hi : i = 0
  · simp only [Pair.eval,hi,ite_true,lineTable,Line.pair]
  simp only [Pair.eval,hi,ite_false,lineTable,Line.pair]
  apply Matrix.ext
  intro j k
  simp only [Matrix.map_apply,Matrix.of_apply]
  split
  · simp [Aff.eval]
    ring
  simp [Aff.eval]

theorem sharedLine {L : Line} (h : Realizes (lineTable L) (universalClosed 0))
    (hn : ∀ s ∈ Icc (0:ℝ) 1, Nonincreasing (L.pair s) (L.normAt s)) :
    LineOfA L := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  have valid (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := h.1 (Slabs.single s) (Slabs.mem_single hs)
  have law (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : L.dynamics s := by
    have hv := valid s hs
    have hp := h.2.2.2 (Slabs.single s) (Slabs.mem_single hs)
    rw [line_eval] at hv hp
    obtain ⟨r,hr,hle,_,hneg⟩ := hv
    let g := L.quad s hs
    refine ⟨⟨r,hr,hle,hneg⟩,g.pos,hn s hs,hp,fun hu =>
      Quad.witness (g := g) (hn s hs) hu ?_⟩
    rintro B hb hb' ⟨x,hx,h1⟩
    obtain ⟨_,_,_,hη,dc⟩ := hp _ hb hb'
    exact no_decay hx zero_lt_one (fun t ht => (h1 _ ht).symm.le.trans (g.upper _)) hη dc
  have red : L.reduction := by
    apply L.reduction_of law
    intro z
    have hv := valid _ (onLine z)
    rw [line_eval] at hv
    obtain ⟨r,_,hle,hz,hn⟩ := hv
    rw [Slabs.reduction] at hz
    exact not_iff_not.mp (hz.symm.trans ((show r = 0 ↔ ¬r < 0 by
      rw [not_lt]; exact ⟨fun e => e.ge,le_antisymm hle⟩).trans (not_congr hn.symm)))
  exact ⟨realization L,classify_line L red input_spec effective_growth,red,law⟩

end SwitchingUES.Supplement
