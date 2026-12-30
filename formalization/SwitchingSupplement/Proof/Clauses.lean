module

public import SwitchingSupplement.Proof.Boxes

/-! Identifying membership in the universal closed set by all the clauses of one computable list. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Nat.Partrec (Code)
open FeedbackProof FeedbackProof.Eff Computable Slabs

abbrev Endpoints := List (ℚ × ℚ)
abbrev Ticket := ℕ × ℕ × ℕ × ℕ × Endpoints

def atEnd (l : Endpoints) (i : ℕ) := (l[i]?).getD (0,0)

def encode (d : ℕ) (l : Endpoints) :=
  Encodable.encode (tab (d+1) fun i =>
    (ratBits (atEnd l i).1,ratBits (atEnd l i).2)) + 1

def aff (e i : ℕ) (q : ℚ) := if i = 0 then left e + (right e - left e) * q else q

def exclude (d e : ℕ) (l : Endpoints) :=
  (tab (d+1) fun i =>
    [below i (aff e i (atEnd l i).1),above i (aff e i (atEnd l i).2)]).flatten

def issue (d : ℕ) (t : Ticket) : List Atom :=
  let (m,e,k,j,l) := t
  let a := Code.evaln k (Code.ofNatCode e) j
  if a = some 0 then shield e else
  if a = some (encode d l) then shield e ++ exclude d e l else gap m

variable {d e : ℕ} {s : Point (d+1)}

theorem enc {r : ℕ} (h : InRecord r s) (hr : r ≠ 0) :
    ∃ l, r = encode d l := by
  rcases h with ⟨h,_⟩|⟨a,b,rfl,_⟩
  · contradiction
  refine ⟨List.ofFn fun i => (a i,b i),?_⟩
  simp [encode,boxCode,atEnd,tab_ofFn ]

theorem exclude_iff (e : ℕ) (l : Endpoints) :
    Pass (slab e s) (exclude d e l) ↔ ¬ InRecord (encode d l) s := by
  have eq : encode d l = boxCode (fun i : Fin (d+1) => (atEnd l i).1)
      (fun i => (atEnd l i).2) := by rw [encode,tab_ofFn]; rfl
  have aux (L : List (List Atom)) :
      Pass (slab e s) L.flatten ↔ ∃ z ∈ L, Pass (slab e s) z := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih,or_and_right,exists_or]
  rw [exclude,aux,tab_ofFn,eq,Regions.inBox,not_forall]
  simp only [List.mem_ofFn,exists_exists_eq_and,pass_cons,le_test,ge_test,pass_nil,or_false,
    mem_Ioo,not_and_or,not_lt]
  refine exists_congr fun i => ?_
  by_cases hi : i = 0
  · subst i
    simp only [aff,slab,Fin.val_zero,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
      add_le_add_iff_left,mul_le_mul_iff_right₀ (sub_pos.mpr (bounds e).2.1)]
  simp [aff,slab,hi,show i.val ≠ 0 from fun h => hi (Fin.ext h)]

theorem issued (hs : s ∈ cube (d+1)) :
    (∀ z, Pass s (issue d z)) ↔ s ∈ universalClosed d := by
  constructor
  · intro h
    have g (m) : Pass s (gap m) := by
      simpa [issue,Code.evaln] using h (m,0,0,0,[])
    rcases (gaps hs).mp g with hz|⟨e,he⟩
    · exact .inl ⟨hs,hz⟩
    obtain ⟨t,ht,rfl⟩ := unmap hs he
    rw [restriction ht]
    refine ⟨ht,?_⟩
    rintro ⟨_,r,⟨j,k,hk⟩,hr⟩
    rw [Option.mem_def] at hk
    have a := h (0,e,k,j,[])
    by_cases h0 : r = 0
    · subst r; simp [issue,hk,safe ht] at a
    obtain ⟨l,rfl⟩ := enc hr h0
    have b := h (0,e,k,j,l)
    simp [issue,hk,h0,safe ht,exclude_iff,hr] at b
  rintro h ⟨m,e,k,j,l⟩
  have a : Pass s (gap m) := (gaps hs).mpr (by
    rcases h with h|h
    · exact .inl h.2
    obtain ⟨f,t,ht,rfl⟩ := mem_iUnion.mp h
    exact .inr ⟨_,first f ht.1⟩) m
  by_cases he : Pass s (shield e)
  · simp only [issue]
    split_ifs <;> simp_all only [pass_append,true_or]
  have b : ∃ t ∈ closedAt (d+1) e, s = slab e t := by
    rcases h with h|h
    · have u := (bounds (e+1)).1.trans (bounds (e+1)).2.1
      exact (he ((pass_cons _ _).mpr (.inl ((le_zero _).mpr (h.2.trans_le u.le))))).elim
    obtain ⟨f,t,ht,rfl⟩ := mem_iUnion.mp h
    obtain rfl := not_not.mp ((safe ht.1).not.mp he)
    exact ⟨_,ht,rfl⟩
  obtain ⟨t,ht,rfl⟩ := b
  dsimp only [issue]
  split
  · next h0 =>
    exact (ht.2 ⟨ht.1,0,⟨j,k,h0⟩,.inl ⟨rfl,fun i =>
      ⟨lt_of_lt_of_le (by norm_num) (ht.1.1 i),lt_of_le_of_lt (ht.1.2 i) (by norm_num)⟩⟩⟩).elim
  split
  · next h1 =>
    exact (pass_append _ _).mpr (.inr ((exclude_iff _ _).mpr fun h' =>
      ht.2 ⟨ht.1,_,⟨j,k,h1⟩,h'⟩))
  exact a


variable {X : Type} [Primcodable X] {a b : X → ℕ}

@[fun_prop] theorem cBelow {q : X → ℚ} (h : Computable a) (u : Computable q) :
    Computable fun x => below (a x) (q x) := h.pair ((const false).pair u)

@[fun_prop] theorem cAbove {q : X → ℚ} (h : Computable a) (u : Computable q) :
    Computable fun x => above (a x) (q x) := h.pair ((const true).pair u)

@[fun_prop] theorem cAff {q : X → ℚ} (ha : Computable a) (hb : Computable b) (hq : Computable q) :
    Computable fun x => aff (a x) (b x) (q x) := by
  unfold aff left right
  exact Eff.choose (Eff.eq hb (const _)) (by fun_prop) hq

@[fun_prop] theorem cEnd {l : X → Endpoints} (h : Computable l) (ha : Computable a) :
    Computable fun x => atEnd (l x) (a x) := by unfold atEnd; fun_prop

theorem cEval {k e j : X → ℕ} (a : Computable k) (b : Computable e) (c : Computable j) :
    Computable (fun x => Code.evaln (k x) (Code.ofNatCode (e x)) (j x)) := by
  rw [← Code.ofNatCode_eq]
  exact Code.primrec_evaln.to_comp.comp ((a.pair ((Computable.ofNat Code).comp b)).pair c)

theorem cEncode {l : X → Endpoints} (d : Computable a) (h : Computable l) :
    Computable fun x => encode (a x) (l x) := by
  have z : Computable (fun x : X × ℕ => atEnd (l x.1) x.2) := cEnd (h.comp fst) snd
  exact natAdd (Computable.encode.comp (table (natAdd d (const 1))
    (g := fun x i => (ratBits (atEnd (l x) i).1,ratBits (atEnd (l x) i).2))
    ((compRatBits.comp (fst.comp z)).pair (compRatBits.comp (snd.comp z))))) (const 1)

theorem cExclude {l : X → Endpoints} (d : Computable a) (e : Computable b) (h : Computable l) :
    Computable fun x => exclude (a x) (b x) (l x) := by
  have z : Computable (fun x : X × ℕ => atEnd (l x.1) x.2) := cEnd (h.comp fst) snd
  exact Eff.flatten (table (natAdd d (const 1)) (g := fun x i =>
    [below i (aff (b x) i (atEnd (l x) i).1),above i (aff (b x) i (atEnd (l x) i).2)])
    (Eff.cons (cBelow snd (cAff (e.comp fst) snd (fst.comp z)))
      (Eff.cons (cAbove snd (cAff (e.comp fst) snd (snd.comp z))) (const []))))

theorem cShield (h : Computable a) : Computable fun x => shield (a x) := by
  unfold shield left right
  apply Eff.cons
  · fun_prop
  apply Eff.choose <;> fun_prop

theorem cGap (h : Computable a) : Computable fun x => gap (a x) := by
  unfold gap left right
  apply Eff.cons
  · fun_prop
  apply Eff.choose <;> fun_prop

theorem cAssemble {d m e k j : X → ℕ} {l : X → Endpoints}
    (hd : Computable d) (hm : Computable m) (he : Computable e) (hk : Computable k)
    (hj : Computable j) (hl : Computable l) :
    Computable fun x => issue (d x) (m x,e x,k x,j x,l x) :=
  let p := cEval hk he hj
  Eff.choose (Eff.eq p (const (some 0))) (cShield he)
    (Eff.choose (Eff.eq p (Primrec.option_some.to_comp.comp (cEncode hd hl)))
      (append (cShield he) (cExclude hd he hl)) (cGap hm))

end SwitchingUES.Supplement.Scanner
