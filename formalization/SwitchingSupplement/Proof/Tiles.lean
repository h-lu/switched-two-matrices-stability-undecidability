module

public import SwitchingSupplement.Proof.Pairing

/-! A single rational polynomial in three scalar inputs and two fixed-size vertices. Witnesses are carried at the destination. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers

abbrev Keys (J : Type) := Unit ⊕ Unit ⊕ Unit ⊕ J ⊕ J

def feed {J : Type} (q c s : ℝ) (x y : J → ℝ) : Keys J → ℝ :=
  Sum.elim (fun _ => q) (Sum.elim (fun _ => c) (Sum.elim (fun _ => s) (Sum.elim x y)))

def pins (z : I × I × I × CodeVec × CodeVec) : Keys Key → ℝ :=
  feed z.1 z.2.1 z.2.2.1 (fun i => z.2.2.2.1 i) (fun i => z.2.2.2.2 i)

theorem port (u : Prog) : Gate pins (fun z =>
    pairing u z.1 (selectGuard z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) :=
  pairing_gate u (Poly.var (V := pins) (.inl ()))
    (fun i => Poly.var (V := pins) (.inr (.inr (.inr (.inl i)))))
    (fun i => Poly.var (V := pins) (.inr (.inr (.inr (.inr i)))))
    (Poly.var (V := pins) (.inr (.inl ()))) (Poly.var (V := pins) (.inr (.inr (.inl ()))))

structure Circuit (u : Prog) (K : Type) where
  F : (Keys Key ⊕ K → ℝ) → ℝ
  rat : Poly id F
  spec : ∀ q c s x y, pairing u q (selectGuard c s) x y ↔
    ∃ w : K → I, F (Sum.elim (pins (q,c,s,x,y)) (fun i => (w i).val)) = 0

theorem circuit (u : Prog) : ∃ K : Type, Nonempty (Fintype K) ∧ Nonempty (Circuit u K) := by
  obtain ⟨A,C,f,hf,e⟩ := port u
  obtain ⟨F,hF,lift⟩ := hf.lift
  refine ⟨C.idx,⟨C.fin⟩,⟨F,hF,fun q c s x y => ?_⟩⟩
  let z := (q,c,s,x,y)
  refine (e z).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨C.get a,(lift (z,a)).trans ha⟩
  rintro ⟨w,hw⟩
  obtain ⟨a,rfl⟩ := C.onto w
  exact ⟨a,(lift (z,a)).symm.trans hw⟩

variable {K : Type} {u : Prog} {d : ℕ} {s : Point (d+1)}

def taps (q c s : ℝ) (a b : Vertex K) : Keys Key ⊕ K → ℝ :=
  Sum.elim (feed q c s (fun i => a (.inl (.inr (.inl i)))) (fun i => b (.inl (.inr (.inl i)))))
    (fun j => b (.inl (.inr (.inr j))))

def Circuit.localEdge (C : Circuit u K) (q c s : ℝ) (a b : Vertex K) :=
  good a ∧ good b ∧ spin b = turn (spin a) ∧ C.F (taps q c s a b) = 0

variable {J : Type}

def join (F : (Keys J → ℝ) → ℝ) (s : Point (d+1)) (a b : J → ℝ) :=
  ∃ i : Fin (d+1), F (feed (point d) (width i) (s i) a b) = 0

structure Tile (J : Type) where
  F : (Keys J → ℝ) → ℝ
  rat : Poly id F
  bounded : ∀ q c s a b, F (feed q c s a b) = 0 →
    (∀ i, |a i| ≤ 1) ∧ (∀ i, |b i| ≤ 1)
  acyclic : ∀ {d : ℕ} (s : Point (d+1)) (f : ℕ → J → ℝ), (∀ n, join F s (f n) (f (n+1))) →
    Function.Injective f
  reads : ∀ {d : ℕ} (s : Point (d+1)), s ∈ Supplement.cube (d+1) →
    (Endless (join F s) ↔ s ∈ universalClosed d)

variable [Fintype K]

private theorem good_alg {X J : Type} {V : X → J → ℝ} (f : X → Vertex K)
    (h : ∀ i, Poly V (fun x => f x i)) : Algebraic V (fun x => good (f x)) := by
  unfold good
  exact (Algebraic.eq (((h _).sq).add (h _).sq) Poly.one).and
    (Algebraic.all (fun i => Algebraic.eq (((h _).sq).add (h _).sq) (h _)))

theorem Circuit.polynomial (C : Circuit u K) :
    ∃ F : (Keys (Full K) → ℝ) → ℝ, Poly id F ∧
      ∀ q c s a b, C.localEdge q c s a b ↔ F (feed q c s a b) = 0 := by
  let A := Keys (Full K) → ℝ
  let a (x : A) (i : Full K) := x (.inr (.inr (.inr (.inl i))))
  let b (x : A) (i : Full K) := x (.inr (.inr (.inr (.inr i))))
  let e (x : A) := C.localEdge (x (.inl ())) (x (.inr (.inl ())))
    (x (.inr (.inr (.inl ())))) (a x) (b x)
  suffices Algebraic id e by
    obtain ⟨F,hf,h⟩ := this
    exact ⟨F,hf,fun q c s v w => h (feed q c s v w)⟩
  have h (i : Full K) : Poly id (fun x => a x i) :=
    Poly.var (V := id (α := A)) (.inr (.inr (.inr (.inl i))))
  have g (i : Full K) : Poly id (fun x => b x i) :=
    Poly.var (V := id (α := A)) (.inr (.inr (.inr (.inr i))))
  refine (good_alg a h).and ((good_alg b g).and (Algebraic.and ?_ ?_))
  · have h₁ : Poly id (fun x => (turn (spin (a x))).1) := by
      simpa [turn,spin] using (((Poly.rat 3).mul (h (.inr (.inr false)))).sub
        ((Poly.rat 4).mul (h (.inr (.inr true))))).div 5
    have h₂ : Poly id (fun x => (turn (spin (a x))).2) := by
      simpa [turn,spin] using (((Poly.rat 4).mul (h (.inr (.inr false)))).add
        ((Poly.rat 3).mul (h (.inr (.inr true))))).div 5
    exact ((Algebraic.eq (g (.inr (.inr false))) h₁).and
      (Algebraic.eq (g (.inr (.inr true))) h₂)).congr (fun _ =>
        ⟨fun ⟨w,y⟩ => Prod.ext w y, fun t => ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩⟩)
  apply Algebraic.eq _ Poly.zero
  apply C.rat.subst (U := id (α := A)) (fun x => taps (x (.inl ())) (x (.inr (.inl ())))
    (x (.inr (.inr (.inl ())))) (a x) (b x))
  rintro ((_|_|_|i|i)|i)
  · exact Poly.var (V := id (α := A)) (.inl ())
  · exact Poly.var (V := id (α := A)) (.inr (.inl ()))
  · exact Poly.var (V := id (α := A)) (.inr (.inr (.inl ())))
  · exact h _
  · exact g _
  · exact g _


theorem tile : ∃ J : Type, Nonempty (Fintype J) ∧ Nonempty (Tile J) := by
  obtain ⟨u,hu⟩ := compute
  obtain ⟨K,⟨inst⟩,⟨C⟩⟩ := circuit u
  obtain ⟨F,hF,g⟩ := C.polynomial
  have edge {d : ℕ} {s : Point (d+1)} {a b : Vertex K} (h : join F s a b) :
      good a ∧ good b ∧ spin b = turn (spin a) ∧
      ∃ i : Fin (d+1), C.F (taps (point d) (width i) (s i) a b) = 0 := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨ha,hb,p,r⟩ := (g _ _ _ _ _).mpr hi
    exact ⟨ha,hb,p,i,r⟩
  refine ⟨Full K,⟨inferInstance⟩,⟨F,hF,?_,?_,?_⟩⟩
  · intro q c s a b h
    have h := (g _ _ _ _ _).mpr h
    exact ⟨h.1.bound,h.2.1.bound⟩
  · intro d s f h
    have inj := clock_inj (fun i => spin (f i)) (fun i => (edge (h i)).1.1)
      (fun i => (edge (h i)).2.2.1)
    exact fun _ _ e => inj (congrArg spin e)
  intro d s hs
  rw [← paths u hu hs]
  constructor
  · rintro ⟨f,hf⟩
    have b (n) := (edge (hf n)).1
    refine ⟨fun i => (b i).node,fun i => ?_⟩
    obtain ⟨j,hj⟩ := (edge (hf i)).2.2.2
    exact ⟨j,(C.spec _ _ _ _ _).mpr ⟨(b (i+1)).wit,hj⟩⟩
  rintro ⟨f,hf⟩
  choose j hj using hf
  choose w hw using fun n => (C.spec _ _ _ _ _).mp (hj n)
  let v (n : ℕ) := vertex bottom (f n) (w (n-1)) (clockPoint n)
  have hv (n) : good (v n) := vertex_good _ _ _ (clock_circle n)
  exact ⟨v,fun n => ⟨j n,(g _ _ _ _ _).mp ⟨hv n,hv (n+1),clock_next n,hw n⟩⟩⟩

end SwitchingUES.Supplement.Scanner
