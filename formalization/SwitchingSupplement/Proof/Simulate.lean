module

public import SwitchingSupplement.Proof.Witness
public import SwitchingSupplement.Proof.Slabs

/-! Directed paths and prefixes produce lossless tests on the required time sets. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors Waves
open scoped Classical

variable {d k n m r : ℕ} {B : Setup n k} {S : Graph.System d k}
  {W : TestRows (GridIx n) (m+1) r} {R : BankRows d n (grade m)}
  {j : Fin (d+1) → Fin n} {x : PathP n} {z : Trace} {v : Law} {s : Point (d+1)} {a t : ℝ}


open Setup

def traverses (S : Graph.System d k) (s : Point (d+1)) (f : ℕ → Node k) (i : ℕ) :=
  (S.E 0).F (f i) (f (i+1)) = 0 ∧ ∀ j, f i (S.E j).rho = s j

theorem simulate (hb : B.Small) (hw : certified B (S.E 0) W) (hr : senses B S j R)
    {f : ℕ → Node k} (hf : ∀ l i, |f l i| ≤ 1)
    {T : Set ℝ} (he : ∀ t ∈ T, traverses S s f (segment t)) :
    ∃ v, Control v ∧ ∃ u, (machine B.U j W R).Track v u s T := by
  let c (i : ℕ) := pack (f i) (f (i+1))
  have hc (i) : Bounded (c i) := by
    rintro (_|⟨b,l⟩)
    · simp [c]
    cases b
    · exact hf _ _
    exact hf _ _
  have h := sequence_flight hb hc (fun _ => rfl)
  refine ⟨_,sequence_control hb hc (fun _ => rfl),_,track (a := 0) h hw hr ?_⟩
  intro t ht
  refine ⟨B.position_real _ _,by simp [sequenceZ,stitch],hb.energy (hc _) _,?_⟩
  let i := segment t
  have hv : Valid (S.E 0) (c i) := .inl ⟨rfl,(he _ ht).1⟩
  rcases offset_time 0 t i with e|e
  · exact ⟨_,hv,(he _ ht).2,by rw [← e]; rfl⟩
  refine ⟨exchange (c i),hv.turn,fun l =>
    ((Graph.valid S l _).mpr hv).coord.symm.trans ((he _ ht).2 l),?_⟩
  change B.position (angle (offset 0 i+t)) (cx (c i)) = _
  rw [e,← B.exchange_pos (angle (0+t)) (exchange (c i)),exchange_twice]

theorem exact_detector (hb : B.Small) (hw : certified B (S.E 0) W)
    (hr : senses B S j R) (hj : Function.Injective j) :
    (machine B.U j W R).Exact (universalClosed d) := by
  refine ⟨fun _ hv _ => recover hb hw hr hj hv,fun s hs => ?_⟩
  obtain ⟨f,hf,g⟩ := (S.reads _ (Slabs.universal_subset d hs)).mpr hs
  exact simulate hb hw hr (fun l => ((S.E 0).bounds (hf l)).1)
    (fun _ _ => ⟨hf _,g _⟩)

abbrev Table (k N : ℕ) := Fin (N+2) × Fin k → ℝ

def Prefix (S : Graph.System d k) (s : Point (d+1)) (N : ℕ) :=
  ∃ a : Table k N, ∀ l : Fin (N+1),
    (S.E 0).F (fun i => a (l.castSucc,i)) (fun i => a (l.succ,i)) = 0 ∧
      ∀ j, a (l.castSucc,(S.E j).rho) = s j

theorem has_prefix (h : s ∈ universalClosed d) (S : Graph.System d k) (N : ℕ) :
    Prefix S s N := by
  obtain ⟨f,hf,g⟩ := (S.reads _ (Slabs.universal_subset d h)).mpr h
  exact ⟨fun z => f z.1.val z.2,fun l => ⟨hf l.val,g l.val⟩⟩

theorem segment_le {N : ℕ} (h : t ∈ Icc (0:ℝ) (N:ℝ)) : segment t ≤ N := by
  have b : (segment t : ℝ) ≤ N := by
    have e := segment_mem h.1
    have g := mul_le_mul_of_nonneg_left Real.two_le_pi (Nat.cast_nonneg (α := ℝ) (segment t))
    linarith [e.1,h.2,Nat.cast_nonneg (α := ℝ) (segment t)]
  exact_mod_cast b

theorem prefix_track (hb : B.Small) (hw : certified B (S.E 0) W) (hr : senses B S j R)
    {N : ℕ} (hp : Prefix S s N) :
    ∃ v, Control v ∧ ∃ u, (machine B.U j W R).Track v u s (Icc (0:ℝ) (N:ℝ)) := by
  obtain ⟨a,ha⟩ := hp
  let f (l : ℕ) (i : Fin k) := a (⟨min l (N+1),by omega⟩,i)
  have g (l : ℕ) (hl : l ≤ N) : traverses S s f l := by
    simp only [traverses,f,min_eq_left (show l ≤ N+1 by omega),
      min_eq_left (show l+1 ≤ N+1 by omega)]
    exact ha ⟨l,by omega⟩
  refine simulate hb hw hr (f := f) ?_ (fun t ht => g _ (segment_le ht))
  intro l
  by_cases hl : l ≤ N
  · exact ((S.E 0).bounds (g l hl).1).1
  have e : f l = f (N+1) := by simp [f,min_eq_right (show N+1 ≤ l by omega)]
  rw [e]
  exact ((S.E 0).bounds (g N le_rfl).1).2

namespace Design
variable (H : Design) (d : ℕ)

abbrev I := Space (H.D.n d) (H.m d)
abbrev J := Ax (H.D.n d)
abbrev O := Out (H.D.n d) (H.m d) (H.r d)

def detector := machine (H.D.B d).U (axis H.D d) (H.W d) (H.R d)

theorem spec : (H.detector d).Exact (universalClosed d) :=
  exact_detector (H.D.small d) (H.proof d) (H.value d) (inj_axis H.D d)

theorem follows {N : ℕ} {s : Point 1} (h : Prefix (H.G.sys 0) s N) :
    ∃ v, Control v ∧ ∃ u, (H.detector 0).Track v u s (Icc (0:ℝ) (N:ℝ)) :=
  prefix_track (H.D.small 0) (H.proof 0) (H.value 0) h

end Design

end SwitchingUES.Supplement.Lift
