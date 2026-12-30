module

public import SwitchingSupplement.Proof.Template
public import SwitchingSupplement.Proof.Horizon

/-! Decision procedure for the full fixed-degree certificate predicate on a rational line. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open QE MvPolynomial FeedbackProof FeedbackProof.Eff Computable
variable {n : ℕ}

def realPair (M : Fin 2 → Mat n ℚ) : Family 2 n := fun i => (M i).map fun a => (a:ℝ)

def criterion (M : Fin 2 → Mat n ℚ) (V : Poly n) (x : State n) : Prop :=
  x ≠ 0 → 0 < eval x V ∧ ∀ i, drift V x ((realPair M i).mulVec x) < 0

def checkAt (M : Fin 2 → Mat n ℚ) (d : ℕ) :=
  let p := template n d
  either (conjunction ((List.range n).map (fun i => atom true (vr i))))
    (both (atom false p) (both (atom false (opp (driftCode (M 0) p)))
      (atom false (opp (driftCode (M 1) p)))))

def slots (n d : ℕ) := (words n d).map slot
def checkAll (M : Fin 2 → Mat n ℚ) (d : ℕ) := allBlock (List.range n) (checkAt M d)
def checkCoeffs (M : Fin 2 → Mat n ℚ) (d : ℕ) := someBlock (slots n d) (checkAll M d)

theorem at_spec (M : Fin 2 → Mat n ℚ) (d : ℕ) (v : Env) :
    Truth v (checkAt M d) ↔ criterion M (poly d (coeffs n v)) (state n v) := by
  have eq : (∀ i ∈ List.range n, v i = 0) ↔ state n v = 0 := by
    exact ⟨fun h => funext fun j => h j (List.mem_range.mpr j.isLt),fun h i hi =>
      congrFun h ⟨i,List.mem_range.mp hi⟩⟩
  simp only [checkAt,true_either,true_all,true_eq,ev_vr,eq,true_both,true_pos,ev_opp,neg_pos,
    drift_spec,template_eval]
  constructor
  · rintro (e|⟨p,h0,h1⟩) hx
    · exact (hx e).elim
    exact ⟨p,by intro i; fin_cases i; exact h0; exact h1⟩
  intro h
  by_cases hx : state n v = 0
  · exact .inl hx
  obtain ⟨p,b⟩ := h hx
  exact .inr ⟨p,b 0,b 1⟩

theorem all_states (M : Fin 2 → Mat n ℚ) (d : ℕ) (v : Env) :
    Truth v (checkAll M d) ↔ ∀ x, criterion M (poly d (coeffs n v)) x := by
  rw [checkAll,all_spec]
  have e (w : Env) (h : SameOff (List.range n) v w) :
      coeffs n w = coeffs n v :=
    funext fun u => h _ (by simp [slot])
  constructor
  · intro h x
    let w := fun i => if hi : i < n then x ⟨i,hi⟩ else v i
    have hw : SameOff (List.range n) v w := fun i hi => by simp [w,mt List.mem_range.mpr hi]
    have r := (at_spec _ _ _).mp (h w hw)
    rw [e w hw,show state n w = x by ext; simp [state,w]] at r
    exact r
  intro h w hw
  rw [at_spec,e w hw]
  exact h _

theorem coefficients (d : ℕ) (a : Word n → ℝ) : ∃ v, SameOff (slots n d) 0 v ∧
    poly d (coeffs n v) = poly d a := by
  classical
  have hi : Function.Injective (@slot n) := fun _ _ e =>
    Encodable.encode_injective (Nat.add_left_cancel e)
  let u := Function.extend (@slot n) a 0
  let v := fun i => if i ∈ slots n d then u i else 0
  refine ⟨v,fun j hj => by simp [v,hj],?_⟩
  apply Finset.sum_congr rfl
  intro w hw
  have h : slot w ∈ slots n d := List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩
  simp only [coeffs,v,ite_eq_left h,u,hi.extend_apply]

theorem checked [NeZero n] (M : Fin 2 → Mat n ℚ) (d : ℕ) :
    (0 < d ∧ Truth 0 (checkCoeffs M d)) ↔ Certificate (realPair M) d := by
  rw [checkCoeffs,some_spec]
  constructor
  · rintro ⟨hd,v,_,h⟩
    have all := (all_states _ _ _).mp h
    have hn : poly d (coeffs n v) ≠ 0 := by
      intro e
      have p := (all 1 one_ne_zero).1
      rw [e,map_zero] at p
      exact lt_irrefl _ p
    exact ⟨hd,_,poly_hom _ _,(poly_hom _ _).totalDegree hn,all⟩
  rintro ⟨hd,V,hV,_,h⟩
  obtain ⟨a,rfl⟩ := represents hV
  obtain ⟨v,hv,e⟩ := coefficients d a
  exact ⟨hd,v,hv,(all_states _ _ _).mpr (by rw [e]; exact h)⟩

theorem comp_check {Z : Type} [Primcodable Z] {d : Z → ℕ} {M : Z → Fin 2 → Mat n ℚ}
    (c : Computable d) (h : ∀ i j k, Computable fun z => M z i j k) :
    Computable fun z => checkCoeffs (M z) (d z) := by
  have p := cTemplate n c
  have u := cDriftCode (M := fun z => M z 0) (h 0) p
  have w := cDriftCode (M := fun z => M z 1) (h 1) p
  have e : Computable fun z => slots n (d z) :=
    Eff.map (cWords n c) (g := fun _ => slot) (cSlot snd)
  exact cSomeBlock e (cAllBlock (const _) (cEither (const _)
    (cBoth (cAtom (const _) p) (cBoth (cAtom (const _) (cOpp u)) (cAtom (const _) (cOpp w))))))

theorem line_decision (L : Line) :
    ComputablePred fun z : ℚ × ℕ => z.2 ∈ degrees L z.1 := by
  let : NeZero L.order := ⟨L.positive.ne'⟩
  have c : ∀ i j k, Computable fun z : ℚ × ℕ => L.pair z.1 i j k := by
    intro i j k
    by_cases h : i = 0
    · simp only [Line.pair,h,ite_true]; exact const _
    simp only [Line.pair,h,ite_false,Matrix.of_apply]
    by_cases a : j = L.row ∧ k = L.col
    · simp only [ite_eq_left a]; fun_prop
    simp only [a,ite_false]; exact const _
  have d := comp_check (M := fun z : ℚ × ℕ => L.pair z.1) snd c
  refine (Eff.and (natLt (const 0) snd) (ground_test d)).of_eq fun z => ?_
  rw [checked]
  have e : realPair (L.pair z.1) = L.pair (z.1:ℝ) := realization L z.1
  rw [e]
  rfl

end SwitchingUES.Supplement.PolyLyap
