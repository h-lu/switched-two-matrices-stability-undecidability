module

public import SwitchingSupplement.Proof.Stationary
public import SwitchingUES.Proof.Uniform

/-! The rational Sylvester kernel on unbounded binary input orders. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement

open FeedbackProof FeedbackProof.Eff Computable

theorem full_re {X : Type} [Primcodable X] {P : X → Prop}
    (h : Semi (fun _ => True) P) : REPred P := by
  obtain ⟨_,hs,e⟩ := h
  exact hs.of_eq fun x => e x trivial

theorem re_any {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {P : X → Y → Prop} (h : REPred (fun z : X × Y => P z.1 z.2)) :
    REPred (fun x => ∃ y, P x y) := by
  let read (i : ℕ) := (Encodable.decode (α := Y) i).getD default
  have c : Computable read := getD Computable.decode (const default)
  refine (re_exists (re_pull h (Computable.fst.pair (c.comp snd)))).of_eq fun x => ?_
  exact ⟨fun ⟨i,hi⟩ => ⟨read i,hi⟩,
    fun ⟨y,hy⟩ => ⟨Encodable.encode y,by simpa [read] using hy⟩⟩

namespace Single
open Tables

def unpackRows (n : ℕ) (U : Rows) : Mat n ℚ := Matrix.of fun i j => entry U i j

def eqZero (n : ℕ) (U : Rows) := ∀ i < n, ∀ j < n, entry U i j = 0

def transposeRows (n : ℕ) (U : Rows) := make n fun i j => entry U j i

def addRows (n : ℕ) (U V : Rows) := make n fun i j => entry U i j + entry V i j

def blockTest (r : Raw) (V : Rows) : Prop :=
  let n := r.2.1
  let U := (r.2.2[0]?).getD []
  ¬ eqZero n V ∧ eqZero n (addRows n (mul n U V) (mul n V (transposeRows n U)))

theorem unRows (n : ℕ) (Q : Mat n ℚ) : unpackRows n (rowsOf Q) = Q := by
  ext i j
  simp [unpackRows,rowsOf,rowOf,entry]

theorem test_zero (n : ℕ) (U : Rows) : eqZero n U ↔ unpackRows n U = 0 := by
  constructor
  · intro h
    ext i j
    exact h i i.isLt j j.isLt
  intro h i hi j hj
  exact congrArg (fun M : Mat n ℚ => M ⟨i,hi⟩ ⟨j,hj⟩) h

theorem unMul (n : ℕ) (U V : Rows) :
    unpackRows n (mul n U V) = unpackRows n U * unpackRows n V := by
  ext i j
  rw [unpackRows,Matrix.of_apply,mul,make_entry,Matrix.mul_apply,← Fin.sum_univ_eq_sum_range]
  rfl

theorem unTrans (n : ℕ) (U : Rows) :
    unpackRows n (transposeRows n U) = (unpackRows n U).transpose := by
  ext i j
  rw [unpackRows,Matrix.of_apply,transposeRows,make_entry]
  rfl

theorem unAdd (n : ℕ) (U V : Rows) :
    unpackRows n (addRows n U V) = unpackRows n U + unpackRows n V := by
  ext i j
  rw [unpackRows,Matrix.of_apply,addRows,make_entry]
  rfl

theorem blockTest_spec (a : Input) (V : Rows) :
    blockTest a.raw V ↔ stationary (a.data ⟨0,a.hm⟩) (unpackRows a.order V) := by
  simp only [blockTest,Input.raw,List.getElem?_ofFn,a.hm,dite_true,Option.getD_some,
    test_zero, unAdd,unTrans,unMul,unRows,stationary,ne_eq]

variable {X : Type} [Primcodable X] {n : X → ℕ} {u v : X → Rows}

@[fun_prop] theorem compZero (hn : Computable n) (hu : Computable u) :
    ComputablePred fun x => eqZero (n x) (u x) := by
  refine all_lt (r := fun x i => ∀ j < n x, entry (u x) i j = 0) hn ?_
  exact all_lt (X := X × ℕ) (u := fun z => n z.1) (r := fun z j => entry (u z.1) z.2 j = 0)
    (hn.comp fst) (by fun_prop)

@[fun_prop] theorem compTransposeRows (hn : Computable n) (hu : Computable u) :
    Computable fun x => transposeRows (n x) (u x) :=
  cMake hn (g := fun x i j => entry (u x) j i) (by fun_prop)

@[fun_prop] theorem compAddRows (hn : Computable n) (hu : Computable u) (hv : Computable v) :
    Computable fun x => addRows (n x) (u x) (v x) :=
  cMake hn (g := fun x i j => entry (u x) i j + entry (v x) i j) (by fun_prop)

theorem obstruction_re : REPred (fun b => ∃ V, blockTest (decodeInput b).raw V) := by
  apply re_any (Y := Rows) (P := fun b V => blockTest (decodeInput b).raw V)
  have c : Computable fun z : Bits × Rows => (decodeInput z.1).raw := compDecodeRaw.comp fst
  have cn := fst.comp (snd.comp c)
  have cu : Computable fun z : Bits × Rows => ((decodeInput z.1).raw.2.2[0]?).getD [] :=
    getD (get (snd.comp (snd.comp c)) (const 0)) (const [])
  exact (Eff.and (compZero cn snd).not
    (compZero cn (compAddRows cn (cMul cn cu snd)
      (cMul cn snd (compTransposeRows cn cu))))).to_re

end Single

end SwitchingUES.Supplement
