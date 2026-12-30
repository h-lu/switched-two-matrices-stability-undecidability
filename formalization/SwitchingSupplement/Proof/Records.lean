module

public import SwitchingSupplement.Proof.Evaluation
public import SwitchingUES.Proof.Decisions
public import SwitchingUES.Proof.Languages

/-! Rational boxes, their numbering and effective emission from certificate tests. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Regions


open Nat.Partrec (Code)
open FeedbackProof FeedbackProof.Eff Computable

variable {p m n : ℕ} {X : Type} [Primcodable X]

theorem emit [Inhabited X] {P : X → Prop} (h : REPred P) {r : X → ℕ} (c : Computable r) :
    ∃ e, ∀ b, Prints e b ↔ ∃ x, P x ∧ r x = b := by
  let f := fun j : ℕ => (Encodable.decode (α := X) j).getD default
  have cf : Computable f := option_getD Computable.decode (const _)
  have a := re_pull h cf
  unfold REPred at a
  obtain ⟨u,hu⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (a.map (g := fun j _ => r (f j)) ((c.comp cf).comp fst)))
  refine ⟨Encodable.encode u, fun b => ?_⟩
  simp only [Prints,← Code.ofNatCode_eq,Denumerable.ofNat_encode,
    ← Code.evaln_complete,hu, Part.mem_map_iff,Part.mem_assert_iff,Part.mem_some_iff]
  constructor
  · rintro ⟨j,_,⟨hj,_⟩,e⟩
    exact ⟨_,hj,e⟩
  rintro ⟨x,hx,he⟩
  refine ⟨Encodable.encode x,(),?_⟩
  simpa [f] using And.intro hx he

theorem bits_inj : Function.Injective ratBits := by
  have h : Function.LeftInverse (fun b => (readQ b).1) ratBits := fun q => by
    have : readQ (ratBits q) = (q,[]) := by simpa using read_q q []
    simp [this]
  exact h.injective

theorem inBox {l u : Fin p → ℚ} {s : Point p} :
    InRecord (boxCode l u) s ↔ ∀ i, s i ∈ Ioo (l i : ℝ) (u i : ℝ) := by
  constructor
  · rintro (⟨h,_⟩|⟨l',u',e,h⟩)
    · exact (Nat.succ_ne_zero _ h).elim
    have he := List.ofFn_injective (Encodable.encode_injective (Nat.succ.inj e))
    intro i
    have hi := congrFun he i
    rw [bits_inj (congrArg Prod.fst hi), bits_inj (congrArg Prod.snd hi)]
    exact h i
  exact fun h => .inr ⟨_,_,rfl,h⟩

abbrev Center (p : ℕ) := Fin p → ℚ

def pt (q : Center p) : Point p := fun i => q i

def window (q : Center p) (a : ℚ) :=
  boxCode (fun i => q i - a) (fun i => q i + a)

theorem inWindow {q : Center p} {a : ℚ} {s : Point p} :
    InRecord (window q a) s ↔ ∀ i, |s i - pt q i| < (a:ℝ) := by
  rw [window,inBox]
  simp only [pt,mem_Ioo,Rat.cast_sub,Rat.cast_add,abs_lt]
  exact forall_congr' fun _ => by constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem cWindow {q : X → Center p} {a : X → ℚ} (hq : Computable q) (ha : Computable a) :
    Computable fun x => window (q x) (a x) :=
  succ.comp (Computable.encode.comp (list_ofFn fun i =>
    (compRatBits.comp (qSub (fin_app.comp hq (const i)) ha)).pair
      (compRatBits.comp (qAdd (fin_app.comp hq (const i)) ha))))

theorem finSum {ι : Type} [Fintype ι] {f : ι → X → ℚ}
    (h : ∀ i, Computable (f i)) :
    Computable fun x => ∑ i, f i x := by
  classical
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simpa using (const (α := X) (0:ℚ))
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using qAdd (h i) ih

def specialize (A : Table p m n ℚ) (q : Center p) : Fin m → Mat n ℚ :=
  fun j => (A j).map (fun f => f.bias + ∑ i, f.slope i * q i)

def inst [NeZero n] [NeZero m] (A : Table p m n ℚ) (q : Center p) : Input :=
  ⟨m,n,NeZero.pos _,NeZero.pos _,specialize A q⟩

theorem inst_real [NeZero n] [NeZero m] (A : Table p m n ℚ) (q : Center p) :
    (inst A q).real = atPoint A (pt q) := by
  funext j
  apply Matrix.ext
  intro i k
  change ((↑((A j i k).bias + ∑ u, (A j i k).slope u * q u):ℝ)) = (A j i k).eval (pt q)
  simp [Aff.eval,pt]

theorem cInst [NeZero n] [NeZero m] (A : Table p m n ℚ) {q : X → Center p}
    (h : Computable q) : Computable fun x => (inst A (q x)).raw := by
  have hq (j : Fin m) (r s : Fin n) : Computable fun x => specialize A (q x) j r s :=
    qAdd (const (A j r s).bias) (finSum (f := fun i x => (A j r s).slope i * q x i)
      fun i => qMul (const ((A j r s).slope i)) (fin_app.comp h (const i)))
  have ht (j : Fin m) (r : Fin n) := list_ofFn (f := fun s x => specialize A (q x) j r s) (hq j r)
  have hu (j : Fin m) := list_ofFn (f := fun r x => rowOf (specialize A (q x) j r)) (ht j)
  have hv := list_ofFn (f := fun j x => rowsOf (specialize A (q x) j)) hu
  exact (const m).pair ((const n).pair hv)

end SwitchingUES.Supplement.Regions
