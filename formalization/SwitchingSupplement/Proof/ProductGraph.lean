module

public import SwitchingSupplement.Proof.Tiles
public import SwitchingUES.Proof.Instance

/-! One polynomial graph with a choice of readout for each parameter. A path must have every specified readout at once. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Graph


open Registers Scanner Waves

structure System (d k : ℕ) where
  E : Fin (d+1) → EdgeSystem k
  same : ∀ i, (E i).F = (E 0).F
  reads : ∀ s ∈ Supplement.cube (d+1),
    (∃ f : ℕ → Waves.Node k, (∀ n, (E 0).F (f n) (f (n+1)) = 0) ∧
      ∀ n i, f n (E i).rho = s i) ↔ s ∈ universalClosed d

variable {d k : ℕ} {J : Type}

theorem valid (G : System d k) (i : Fin (d+1)) (a : Waves.Data k) :
    Valid (G.E i) a ↔ Valid (G.E 0) a := by simp only [Valid,G.same i]

abbrev Cells (J : Type) (d : ℕ) := J ⊕ Fin (d+1) × Bool
abbrev Grid (J : Type) (d : ℕ) := Cells J d → ℝ

def portAt (i : Fin (d+1)) : Cells J d := .inr (i,false)
def view (x : Grid J d) : Point (d+1) := fun i => x (portAt i)
def raw (x : Grid J d) : J → ℝ := x ∘ Sum.inl

def metric (x : Grid J d) := ∀ i, view x i ^ 2 + x (.inr (i,true))^2 = view x i

theorem unit {x : Grid J d} (h : metric x) (i : Fin (d+1)) : view x i ∈ I := by
  constructor <;> nlinarith [h i,sq_nonneg (view x i - 1)]

theorem bounded {x : Grid J d} (h : metric x) (hb : ∀ j, |raw x j| ≤ 1)
    (i : Cells J d) : |x i| ≤ 1 := by
  rcases i with j|⟨j,b⟩
  · exact hb j
  apply abs_le_of_sq_le_sq _ zero_le_one
  cases b
  · change view x j ^ 2 ≤ _
    nlinarith [h j,(unit h j).2]
  nlinarith [h j,(unit h j).2]

def link (T : Tile J) (x y : Grid J d) :=
  metric x ∧ metric y ∧ view x = view y ∧ Scanner.join T.F (view x) (raw x) (raw y)

theorem alg_any {A X K : Type} [Fintype A] {V : X → K → ℝ} {p : X → A → Prop}
    (h : ∀ i, Algebraic V (fun x => p x i)) : Algebraic V (fun x => ∃ i, p x i) := by
  classical
  suffices ∀ s : Finset A, Algebraic V (fun x => ∃ i ∈ s, p x i) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Poly.one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,u,e⟩ := h i
    obtain ⟨b,v,g⟩ := ih
    exact ⟨_,u.mul v,fun x => by simp [mul_eq_zero,← e,← g]⟩

theorem metric_poly {X K : Type} {V : X → K → ℝ} (v : X → Grid J d)
    (h : ∀ i, Poly V (fun x => v x i)) : Algebraic V (fun x => metric (v x)) :=
  Algebraic.all (fun i => Algebraic.eq (((h (portAt i)).sq).add (h (.inr (i,true))).sq) (h (portAt i)))

theorem link_alg (T : Tile J) : Algebraic (both (Cells J d)) (Function.uncurry (link T)) := by
  let V := both (Cells J d)
  have a (i : Cells J d) : Poly V (fun z => z.1 i) := Poly.var (V := V) (.inl i)
  have b (i : Cells J d) : Poly V (fun z => z.2 i) := Poly.var (V := V) (.inr i)
  apply (metric_poly Prod.fst a).and
  apply (metric_poly Prod.snd b).and
  have eq : Algebraic V (fun z => view z.1 = view z.2) :=
    (Algebraic.all (fun i => Algebraic.eq (a (portAt i)) (b (portAt i)))).congr
      fun _ => funext_iff.symm
  apply eq.and
  apply alg_any
  intro i
  apply Algebraic.eq _ Poly.zero
  apply T.rat.subst (U := V)
    (fun z => feed (point d) (width i) (view z.1 i) (raw z.1) (raw z.2))
  rintro (_|_|_|j|j)
  · simpa [point,feed] using Poly.rat (V := V) (5 / 2^(d+3))
  · exact Poly.rat _
  · exact a _
  · exact a _
  · exact b _

def insert (s : Point (d+1)) (v : J → ℝ) : Grid J d :=
  Sum.elim v (fun z => if z.2 then Real.sqrt (s z.1 - s z.1 ^ 2) else s z.1)

theorem lift_good {s : Point (d+1)} (h : s ∈ Supplement.cube (d+1)) (a : J → ℝ) :
    metric (insert s a) := by
  intro i
  change s i ^ 2 + Real.sqrt (s i - s i ^ 2) ^ 2 = s i
  have a : 0 ≤ s i := h.1 i
  have b : s i ≤ 1 := h.2 i
  rw [Real.sq_sqrt (by nlinarith)]; ring

theorem accepts (T : Tile J) {s : Point (d+1)} (h : s ∈ Supplement.cube (d+1)) :
    (∃ f : ℕ → Grid J d, (∀ n, link T (f n) (f (n+1))) ∧ ∀ n, view (f n) = s) ↔
      s ∈ universalClosed d := by
  rw [← T.reads s h]
  constructor
  · rintro ⟨f,hf,g⟩
    exact ⟨fun n => raw (f n),fun n => g n ▸ (hf n).2.2.2⟩
  rintro ⟨f,hf⟩
  exact ⟨fun n => insert s (f n),fun n => ⟨lift_good h _,lift_good h _,rfl,hf n⟩,fun _ => rfl⟩


theorem product (T : Tile J) (e : Cells J d ≃ Fin k) : ∃ S : System d k,
    (∀ i, (S.E i).rho = e (portAt i)) ∧
    (∀ a b, (S.E 0).F a b = 0 ↔ link T (a ∘ e) (b ∘ e)) := by
  obtain ⟨F,hF,h⟩ := link_alg (d := d) T
  have spec (x y) : F (x,y) = 0 ↔ link T x y := (h (x,y)).symm
  let E (i : Fin (d+1)) : Equations (Cells J d) :=
    { F := fun x y => F (x,y)
      polynomial := hF
      rho := portAt i
      bounds := by
        intro x y l
        obtain ⟨a,b,_,j,t⟩ := (spec x y).mp l
        obtain ⟨r,s⟩ := T.bounded _ _ _ _ _ t
        exact ⟨bounded a r,bounded b s⟩
      parameter := by
        intro x y l
        obtain ⟨a,_,b,_⟩ := (spec x y).mp l
        exact ⟨unit a i,congrFun b i⟩
      acyclic := by
        intro f hf
        have r (n) := (spec _ _).mp (hf n)
        have u (n) : view (f n) = view (f 0) := by
          induction n with
          | zero => rfl
          | succ n ih => exact (r n).2.2.1.symm.trans ih
        have w := T.acyclic (view (f 0)) (fun n => raw (f n))
          (fun n => u n ▸ (r n).2.2.2)
        exact fun _ _ l => w (congrArg raw l) }
  refine ⟨⟨fun i => (E i).reindex e,fun _ => rfl,?_⟩,fun _ => rfl,fun _ _ => spec _ _⟩
  intro s hs
  rw [← accepts T hs]
  constructor
  · rintro ⟨f,hf,g⟩
    exact ⟨fun i => f i ∘ e,fun i => (spec _ _).mp (hf i),fun i => funext (g i)⟩
  rintro ⟨f,hf,g⟩
  have he (i) : (f i ∘ e.symm) ∘ e = f i := by ext; simp
  refine ⟨fun i => f i ∘ e.symm,fun i => (spec _ _).mpr ?_,fun i j => ?_⟩
  · rw [he,he]; exact hf i
  change f i (e.symm (e (portAt j))) = s j
  rw [e.symm_apply_apply]
  exact congrFun (g i) j

end SwitchingUES.Supplement.Graph
