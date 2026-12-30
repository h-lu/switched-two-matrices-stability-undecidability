module

public import SwitchingSupplement.Proof.Signals
public import SwitchingSupplement.Proof.Choice

/-! A total effective choice of a small pulse bank. The test ranges over every bounded parameter and the full phase ball. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Waves Tensors FeedbackProof FeedbackProof.Eff
open SwitchingUES.Supplement.Uniform

variable {X : Type} [Context X] {n k : X → ℕ}
  {B : (x : X) → Setup (n x) (k x)} {p : X → Phase}
  {x : (y : X) → Ax (n y) → ℂ} {a : (y : X) → Waves.Data (k y)}

theorem circle (h : ZV p) : Test fun y => (p y).circle :=
  (((h.use (M.const false)).pow (C.const 2)).add
    ((h.use (M.const true)).pow (C.const 2))).eq AZ.one

theorem sized (hn : C n) (hx : ZV x) {z : X → ℂ} (hz : AZ z) :
    Al fun y => Waves.size (x y) (z y) :=
  ((ax hn).add (v := fun y i => Complex.normSq (x y i)) (AZ.norm hx)).add hz.norm

theorem in_ball (hp : ZV p) (hk : C k) (ha : AV a) :
    Test fun y => (p y,a y) ∈ box (k y) := by
  have t : Test fun y => ∀ i, Complex.normSq (p y i) ≤ 1 :=
    (Uniform.Listed.fixed Bool).every ((AZ.norm hp).le Al.one)
  have b : Test fun y => ∀ i, a y i ^ 2 ≤ 1 :=
    (slots hk).every ((Al.pow ha (C.const 2)).le Al.one)
  exact (t.and b).congr fun y => by
    simp [box,Metric.mem_closedBall,pi_norm_le_iff_of_nonneg zero_le_one,
      Complex.normSq_eq_norm_sq,sq_le_one_iff_abs_le_one]

theorem cLead (h : C n) (hp : ZV p) (ha : AV a) :
    AZ fun y => leading (n y) (p y) (a y) := by
  have c : AZ fun _ : X => (1:ℂ)/32 := by
    simpa using AZ.rat (X := X) (C.const ((1:ℚ)/32))
  have d : AZ fun _ : X => (2:ℂ)*(1/32) := by
    simpa using AZ.rat (X := X) (C.const ((2:ℚ)*(1/32)))
  exact c.add (((AZ.real (ha.use M.none)).mul d).mul
    ((hp.use (M.const true)).pow ((C.const 2).natMul h).natSucc))

theorem meets_test (h : Tuned B) (hp : ZV p) (ha : AV a) :
    Test fun y => meets (B y) (p y,a y) := by
  have j : Al fun _ : X => (1:ℝ)/4 := by simpa using Al.rational (X := X) (1/4)
  have k : Al fun _ : X => (1:ℝ)/64 := by simpa using Al.rational (X := X) (1/64)
  have e := (h.thrust hp (.real ha)).re.sub (cLead h.count hp ha).re
  exact ((sized h.count (h.position hp (.real ha)) AZ.zero).lt j).and
    (((k.neg.lt e).and (e.lt k)).congr fun _ => abs_lt.symm)

def fits {n k : ℕ} (B : Setup n k) := ∀ q ∈ box k, meets B q

theorem fits_test (h : Tuned B) : Test fun y => fits (B y) := by
  simp only [fits,Prod.forall]
  apply (Uniform.Listed.fixed Bool).allC
  apply (slots (h.arity.restrict src)).allReal
  have e := (h.via (src (I := fun _ => Bool × Bool))).via
    (src (I := fun z => Slot (k z.src)))
  have p := (ZV.read (I := fun _ : X => Bool)).via (src (I := fun z => Slot (k z.src)))
  exact (in_ball p e.arity AV.read).imp (meets_test e p AV.read)

theorem fits_ex {n k : ℕ} (h : large n k) : ∃ m, fits (family h m) := by
  have compact : IsCompact (box k) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact uniform_choice (P := fun m => meets (family h m)) compact (eventually_meets h)

structure Driver (G : Graph.Master) where
  n : ℕ → ℕ
  B : ∀ d, Setup (n d) (G.k d)
  width : ∀ d, d+1 ≤ n d
  small : ∀ d, (B d).Small
  tuned : Tuned B

theorem driver (G : Graph.Master) : Nonempty (Driver G) := by
  let N d := 2 * G.k d + 6 + (d+1)
  have big (d) : large (N d) (G.k d) := Nat.le_add_right .. 
  have c : C N := (((C.const 2).natMul G.size).natAdd (C.const 6)).natAdd C.main.natSucc
  have w : Tuned (fun z : Trial => family (big z.1) z.2) :=
    tuned (c.restrict C.dim.over) (G.size.restrict C.dim.over) C.trial _
  obtain ⟨f,u,e⟩ := ((fits_test w).close fun _ => trivial).semi.select
    (p := fun d m => fits (family (big d) m)) (fun d => fits_ex (big d))
  exact ⟨N,fun d => family (big d) (f d),fun _ => Nat.le_add_left ..,
    fun d => small_of_meets _ (e d),tuned c G.size u big⟩

end SwitchingUES.Supplement.Harmonic
