module

public import SwitchingSupplement.Proof.Symbolic

/-! Block quantification over actual real functions on variable finite index types. Deeper variables never overwrite earlier blocks. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable QE
variable {X Y : Type} [Context X] [Context Y] {I : X → Type} [∀ x, Named (I x)]

theorem Listed.add [∀ x, Fintype (I x)] {v : ∀ x, I x → ℝ} (h : Listed I)
    (hv : Al fun z : Sigma I => v z.1 z.2) : Al (fun x => ∑ i, v x i) := by
  obtain ⟨l,c,e⟩ := h.unique
  obtain ⟨p,hp,b⟩ := hv
  let f (x : X) (i : I x) := p ⟨x,i⟩
  refine ⟨fun x => total ((l x).map (f x)),
    (c.collect (f := f) hp).lift (cTotal Computable.id),fun x a ha => ?_⟩
  rw [total_eq,List.map_map,sum_map e]
  exact Finset.sum_congr rfl fun i _ => b ⟨x,i⟩ a ha

theorem Listed.mul [∀ x, Fintype (I x)] {v : ∀ x, I x → ℝ} (h : Listed I)
    (hv : Al fun z : Sigma I => v z.1 z.2) : Al (fun x => ∏ i, v x i) := by
  obtain ⟨l,c,e⟩ := h.unique
  obtain ⟨p,hp,b⟩ := hv
  let f (x : X) (i : I x) := p ⟨x,i⟩
  refine ⟨fun x => QE.prod ((l x).map (f x)),
    (c.collect (f := f) hp).lift (cProd Computable.id),fun x a ha => ?_⟩
  rw [QE.prod_eq,List.map_map,prod_map e]
  exact Finset.prod_congr rfl fun i _ => b ⟨x,i⟩ a ha

theorem Listed.every {p : (x : X) → I x → Prop} (h : Listed I)
    (hp : Test fun z : Sigma I => p z.1 z.2) : Test (fun x => ∀ i, p x i) := by
  obtain ⟨l,c,e⟩ := h
  obtain ⟨v,u,b⟩ := hp
  let f (x : X) (i : I x) := v ⟨x,i⟩
  refine ⟨fun x => conjunction ((l x).map (f x)),
    (c.collect (f := f) u).lift (cConjunction Computable.id),fun x a ha => ?_⟩
  rw [true_all]
  simp only [e, forall_true_left]
  exact forall_congr' fun i => b ⟨x,i⟩ a ha

theorem Listed.exists_ {p : (x : X) → I x → Prop} (h : Listed I)
    (hp : Test fun z : Sigma I => p z.1 z.2) : Test (fun x => ∃ i, p x i) :=
  (h.every (p := fun x i => ¬p x i) hp.not).not.congr fun _ => by simp

structure Block {X : Type} (I : X → Type) where
  src : X
  val : I src → ℝ

def tag {x : X} (i : I x) := Nat.pair (Context.level X) (name i)

theorem tag_inj {x : X} {i j : I x} : tag (I := I) i = tag (I := I) j ↔ i = j := by
  simp [tag]

instance : Context (Block I) where
  input z := input z.src
  level := Context.level X + 1
  knows z v := knows z.src v ∧ ∀ i, v (tag (I := I) i) = z.val i
  later z v w h e := ⟨Context.later z.src v w h.1 fun i h => e i (Nat.lt_succ_of_lt h),
    fun i => (e _ (by simp [tag])).trans (h.2 i)⟩

theorem src : Over (Block.src (I := I)) := ⟨C.input,fun _ _ e => e.1⟩

theorem slot {r : Y → Block I} (hr : Over r) {i : (y : Y) → I (r y).src} (hi : M i) :
    Al fun y => (r y).val (i y) := by
  refine ⟨fun y => vr (tag (I := I) (i y)),
    ((C.const (Context.level X)).join hi.run).lift (cVr Computable.id),fun y v h => ?_⟩
  rw [ev_vr]
  exact (hr.keep _ _ h).2 _

theorem read : Al fun z : Σ w : Block I, I w.src => z.1.val z.2 :=
  slot (I := I) base index

theorem Listed.bind (h : Listed I) {p : (x : X) → (I x → ℝ) → Prop}
    (hp : Test fun z : Block I => p z.src z.val) :
    Test fun x => ∃ y : I x → ℝ, p x y := by
  classical
  obtain ⟨l,c,e⟩ := h
  obtain ⟨u,cu,b⟩ := hp
  let is (x : X) := (l x).map (tag (I := I))
  have ci : C is := c.collect (f := fun _ => tag (I := I)) ((C.const _).join index.run)
  let j (x : X) : Block I := ⟨x,0⟩
  have t : C (fun x => u (j x)) := cu.via (r := j) C.input
  refine ⟨fun x => someBlock (is x) (u (j x)),ci.lift₂ t (cSomeBlock fst snd),fun x v hv => ?_⟩
  rw [some_spec]
  have obs (w : Env) (hw : SameOff (is x) v w) : knows x w := by
    refine Context.later x v w hv ?_
    intro k hk
    apply hw
    intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [tag] at hk
  have same (y : I x → ℝ) : u (j x) = u ⟨x,y⟩ := by
    obtain ⟨f,_,r⟩ := cu
    exact (r (j x)).symm.trans (r ⟨x,y⟩)
  constructor
  · rintro ⟨w,hw,bw⟩
    let y (i : I x) := w (tag (I := I) i)
    exact ⟨y,(b ⟨x,y⟩ w ⟨obs w hw,fun _ => rfl⟩).mp (same y ▸ bw)⟩
  rintro ⟨y,hy⟩
  let w (k : ℕ) := if h : ∃ i : I x, tag (I := I) i = k then y h.choose else v k
  have hw : SameOff (is x) v w := by
    intro k hk
    exact dite_eq_right (fun ⟨i,hi⟩ => hk (List.mem_map.mpr ⟨i,e x i,hi⟩))
  have hb : knows (⟨x,y⟩ : Block I) w := by
    refine ⟨obs w hw,fun i => ?_⟩
    have a : ∃ j : I x, tag (I := I) j = tag (I := I) i := ⟨i,rfl⟩
    rw [show w (tag (I := I) i) = y a.choose from dite_eq_left a,tag_inj.mp a.choose_spec]
  exact ⟨w,hw,(same y).symm ▸ (b ⟨x,y⟩ w hb).mpr hy⟩

theorem Listed.allReal (h : Listed I) {p : (x : X) → (I x → ℝ) → Prop}
    (hp : Test fun z : Block I => p z.src z.val) :
    Test fun x => ∀ y : I x → ℝ, p x y :=
  (h.bind (p := fun x y => ¬ p x y) hp.not).not.congr fun _ => by simp

end SwitchingUES.Supplement.Uniform
