module

public import SwitchingSupplement.Proof.Fabric
public import SwitchingSupplement.Proof.Arcs

/-! Exact varying sites of the second matrix and rank-one differences for every rational scaling of the column. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils Dynamics Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

abbrev All (p : ℕ) (I J O : Type) := Full (Space p I J) (Out p J O)
abbrev Layout (p : ℕ) (I J O : Type) (n : ℕ) := All p I J O ≃ Fin n

def address (i : Fin p) : All p I J O := orig (rr i false)
def common : All p I J O := orig zx


variable (S : Detector p I J O) (e : Layout p I J O n) (ω : Z (Out p J O) → ℚ)
  (ξ : ℚ) (s t : Point p)

def rowsAt : Fin p ↪ Fin n where
  toFun i := e (address i)
  inj' := by
    intro i j h
    simpa [address,orig,rr,block] using e.injective h

omit [Fintype I] [Fintype J] [Fintype O] in
include e in
theorem order : 0 < n := Nat.zero_lt_of_lt (e common).isLt

def pair : Pair p :=
  fabricate e (order e) ((column_pattern S ξ).tag ω)

theorem pair_eq :
    (pair S e ω ξ).eval s = family e (fun s => damped (body S ξ s) ω) s :=
  fabricated e _ _ s

theorem rep : Represents e ((pair S e ω ξ).eval s) (damped (body S ξ s) ω) :=
  table_rep e _ _ s

theorem value (i j : All p I J O) :
    (pair S e ω ξ).eval s 1 (e i) (e j) =
      damped (body S ξ s) ω (1/2) (pin j) i := by
  rw [pair_eq,entry]; rfl

theorem variable_entry (l : Fin p) :
    (pair S e ω ξ).eval s 1 (rowsAt e l) (e common) = -(κ ξ s l)/2 := by
  change (pair S e ω ξ).eval s 1 (e (address l)) (e common) = _
  rw [value]
  have a : pull (body S ξ s) (1/2) (pin common) (rr l false) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    simp [pin,common,orig,g,plane]
  change spin (S.freq l) ((pin common : Vec (All p I J O)) ∘ orig ∘ rr l) false -
    (1/2 * pin (common (O := O)) (orig (zy l)) + κ ξ s l * (1/2) *
      (pin (common (I := I) (J := J) (p := p) (O := O)) common)) -
        pull (body S ξ s) (1/2) (pin common) (rr l false) = _
  rw [a]
  simp [spin,pin,common,orig,rr,block,zx,zy]
  ring

theorem unchanged (v : ℝ) (x : Vec (All p I J O)) (i : All p I J O)
    (b : i ∈ range address → x common = 0) :
    damped (body S ξ s) ω v x i = damped (body S ξ t) ω v x i := by
  rcases i with ((_|_|_)|⟨l,_|_|_|_|_|_⟩)|_|_|_
  all_goals try rfl
  have z := b ⟨l,rfl⟩
  change x (orig zx) = 0 at z
  change (spin _ _ false - (v * x (orig (zy l)) + κ ξ s l * v * x (orig zx))) - _ =
    (spin _ _ false - (v * x (orig (zy l)) + κ ξ t l * v * x (orig zx))) - _
  rw [z,mul_zero,mul_zero]
  rfl

theorem fixed (i j : Fin n) (h : ¬(j = e common ∧ i ∈ range (rowsAt e))) :
    (pair S e ω ξ).eval s 1 i j = (pair S e ω ξ).eval t 1 i j := by
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [value,value]
  apply unchanged
  rintro ⟨l,rfl⟩
  exact ite_eq_right (fun a => h ⟨congrArg e a.symm,⟨l,rfl⟩⟩)

theorem sparse (i j : Fin n) :
    Varies (pair S e ω 1) i j ↔ j = e common ∧ i ∈ range (rowsAt e) := by
  constructor
  · rintro ⟨s,_,t,_,h⟩
    exact of_not_not fun u => h (fixed S e ω _ s t i j u)
  rintro ⟨rfl,l,rfl⟩
  refine ⟨0,⟨le_rfl,fun _ => zero_le_one⟩,1,⟨fun _ => zero_le_one,le_rfl⟩,?_⟩
  rw [variable_entry,variable_entry]
  norm_num [κ]

theorem rank : ((pair S e ω ξ).eval s 1 - (pair S e ω ξ).eval t 1).rank ≤ 1 := by
  let A := (pair S e ω ξ).eval s 1 - (pair S e ω ξ).eval t 1
  have h : A = Matrix.vecMulVec (fun i => A i (e common)) (pin (e common)) := by
    ext i j
    change A i j = A i (e common) * pin (e common) j
    by_cases b : j = e common
    · simp [pin,b]
    rw [show pin (e common) j = 0 from ite_eq_right b,mul_zero]
    simp [A,fixed S e ω ξ s t i j (fun g => b g.1)]
  change A.rank ≤ 1
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

variable {S} {K : Set (Point p)}

theorem realizes (he : S.Exact K) (hξ : ξ ∈ Ioc (0:ℚ) 1) :
    Realizes (pair S e ω ξ) K :=
  Tag.realize (D := body S ξ) e (fun _ h => ⟨_,_,balanced S (Ioc_subset_Icc_self hξ) h⟩)
    (rep S e ω ξ) (fun _ _ => circuit he hξ.1.ne')

theorem one_column (he : S.Exact K) (lie : ∀ s ∈ cube p, Generates ((pair S e ω 1).eval s)) :
    OneColumn (pair S e ω 1) := by
  refine ⟨⟨_,rowsAt e,sparse S e ω⟩,fun s hs => ?_⟩
  have a := balanced S (ξ := 1) (by norm_num) hs
  let : NeZero (pair S e ω 1).order := ⟨(order e).ne'⟩
  exact ⟨lie _ hs,(quad a e).w,(quad a e).pos,Tag.norms a (rep S e ω 1 s)
    (circuit he one_ne_zero)⟩

end SwitchingUES.Supplement.Column
