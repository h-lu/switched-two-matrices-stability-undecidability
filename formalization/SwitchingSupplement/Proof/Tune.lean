module

public import SwitchingSupplement.Proof.ClockCode

/-! Compile the normalized characteristic differential operator by iterating second derivatives. The omit argument removes one rotation plane for a state coordinate. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Waves QE FeedbackProof FeedbackProof.Eff Computable
open SwitchingUES.Supplement.Uniform

def update (w : ℚ) (p : RP) := plus p (times (lit w) (diff (diff p)))

theorem cUpdate : Computable₂ update :=
  (cPlus snd (cTimes (cLit fst) (cDiff.comp (cDiff.comp snd)))).to₂

theorem cFold : Computable₂ fun (l : List ℚ) (p : RP) => l.foldr update p :=
  (Eff.foldr fst snd (g := fun _ => update)
    (cUpdate.comp (fst.comp snd) (snd.comp snd))).to₂

variable {n : ℕ} (U : Bank n)

theorem d_tune (s : Finset (Fin n)) (k : ℕ) (f : Ang) :
    angular (U.tunePoly s k f) = U.tunePoly s (k+1) f := by
  have d_sum {I : Type} (u : Finset I) (g : I → Ang) :
      angular (∑ i ∈ u, g i) = ∑ i ∈ u, angular (g i) := by
    classical
    induction u using Finset.induction_on with
    | empty => simp [angular]
    | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,d_add,ih]
  unfold Bank.tunePoly
  rw [d_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d_prod,d_const,zero_mul,zero_add,Nat.add_right_comm k 1,Function.iterate_succ_apply']

theorem tune_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (k : ℕ) (f : Ang) :
    U.tunePoly (insert i s) k f = U.tunePoly s k f +
      MvPolynomial.C ((U.w i : ℚ)⁻¹ ^ 2) * U.tunePoly s (k+2) f := by
  unfold Bank.tunePoly
  rw [Finset.sum_powerset_insert hi,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have h : i ∉ u := fun h => hi (Finset.mem_powerset.mp hu h)
  rw [Finset.card_insert_of_notMem h,show k+2*(u.card+1) = k+2+2*u.card by omega,
    Bank.wt,Finset.prod_insert h,map_mul,mul_assoc]; rfl

def weights (skip : Option (Fin n)) (i : Fin n) : ℚ :=
  if some i = skip then 0 else (U.w i : ℚ)⁻¹ ^ 2

theorem fold_spec (skip : Option (Fin n)) (l : List (Fin n)) (hl : l.Nodup)
    (p : RP) (k : ℕ) (e : Ang) (h : decode p = angular^[k] e) :
    decode ((l.map (weights U skip)).foldr update p) =
      U.tunePoly (l.toFinset.filter fun i => some i ≠ skip) k e := by
  induction l with
  | nil => simp [Bank.tunePoly,Bank.wt,h]
  | cons a l ih =>
    have t := List.nodup_cons.mp hl
    simp only [List.map_cons,List.foldr_cons,update,add,mul,literal,diff_spec,ih t.2,
      List.toFinset_cons,Finset.filter_insert,weights]
    have ha : a ∉ (l.toFinset.filter fun i => some i ≠ skip) := by simp [t.1]
    by_cases b : some a = skip
    · simp [b]
    rw [ite_eq_right b,ite_eq_left b,tune_insert U ha,d_tune,d_tune]

variable {X : Type} [Context X] {m : X → ℕ} {V : (x : X) → Bank (m x)} {p : X → Ang}

def Freq (V : (x : X) → Bank (m x)) := RV fun x => (V x).w

theorem Freq.get (h : Freq V) {i : (x : X) → Fin (m x)} (hi : M i) :
    Uniform.C fun x => (V x).w (i x) := RV.use h hi

theorem Freq.via {Y : Type} [Context Y] {r : Y → X} (h : Freq V) (e : Over r) :
    Freq fun y => V (r y) := RV.via h e

theorem Clock.d (h : Clock p) : Clock fun x => angular (p x) := by
  obtain ⟨f,c,e⟩ := h
  exact ⟨_,c.lift cDiff,fun x => (diff_spec _).trans (congrArg angular (e x))⟩

theorem Clock.tune (hn : Uniform.C m) (fr : Freq V) {s : (x : X) → Option (Fin (m x))}
    (hs : M s) (k : ℕ) (e : X → Ang) (h : Clock fun x => angular^[k] (e x)) :
    Clock fun x => (V x).tunePoly (Finset.univ.filter fun i => some i ≠ s x) k (e x) := by
  have u : Uniform.C (fun x => (List.finRange (m x)).map (weights (V x) (s x))) := by
    apply (Entries.fin hn).collect (f := fun x => weights (V x) (s x))
    have b := Uniform.base (I := fun x => Fin (m x))
    exact (Uniform.index.some.eq (hs.restrict b)).choose (Uniform.C.const 0)
      (((fr.via b).get Uniform.index).qNat.qInv.qPow (Uniform.C.const 2))
  obtain ⟨p,c,hp⟩ := h
  refine ⟨_,u.lift₂ c cFold,fun x => ?_⟩
  have he : (List.finRange (m x)).toFinset = Finset.univ := by ext; simp
  simpa only [he] using fold_spec (V x) (s x) _ (List.nodup_finRange (m x)) (p x) k (e x) (hp x)


theorem Clock.force (hn : Uniform.C m) (fr : Freq V) (h : Clock p) :
    Clock fun x => (V x).forcePoly (p x) :=
  (Clock.tune hn fr M.none 0 p h).congr (fun _ => by simp [Bank.forcePoly])

theorem Clock.state (hn : Uniform.C m) (fr : Freq V) (h : Clock p)
    {i : (x : X) → Ax (m x)} (hi : M i) : Clock fun x => (V x).statePoly (p x) (i x) := by
  have a (x : X) : (Finset.univ.filter fun j => some j ≠ some (i x).1) =
      Finset.univ.erase (i x).1 := by ext; simp
  have z := (fr.get hi.left).qNat
  have t := Clock.tune hn fr hi.left.some 0 p h
  have u := Clock.tune hn fr hi.left.some 1 p h.d
  exact (Clock.choose hi.right.bool ((Clock.rat z.qInv).mul t)
    ((Clock.rat (z.qPow (Uniform.C.const 2)).qInv).mul u)).congr fun x => by rw [a]; rfl

end SwitchingUES.Supplement.Harmonic
