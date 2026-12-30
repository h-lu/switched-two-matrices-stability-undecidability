module

public import SwitchingSupplement.Proof.Rescale

/-! Uniform transformations of variable-size coefficient tables, including binary serialization. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement


open FeedbackProof FeedbackProof.Eff Computable Tables

variable {p d n : ℕ}

def Pair.input (P : Pair p) : Input :=
  ⟨p + 2, P.order, Nat.zero_lt_succ _, P.positive,
    Fin.cons P.first (Fin.cons (P.second.map Aff.bias)
      (fun i => P.second.map (fun f => f.slope i)))⟩

def Pair.raw (P : Pair p) : Raw :=
  (p+2, P.order, rowsOf P.first :: rowsOf (P.second.map Aff.bias) ::
    List.ofFn (fun i => rowsOf (P.second.map (fun f => f.slope i))))

theorem Pair.input_raw (P : Pair p) : P.input.raw = P.raw := by
  simp only [Pair.input,Input.raw,Pair.raw,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

theorem Pair.serialize (P : Pair p) : SwitchingUES.serialize P.raw = P.bits :=
  P.input_raw ▸ serialize_raw P.input

theorem Pair.parse (P : Pair p) : SwitchingUES.parse P.bits = P.raw :=
  (parse_bits P.input).trans P.input_raw

namespace Slabs

def substitute (r : Raw) (e : ℕ) : Raw :=
  let l := r.2.2
  let A := (l[0]?).getD []
  let B := (l[1]?).getD []
  let C := (l[2]?).getD []
  (r.1, r.2.1, A :: make r.2.1 (fun i j => entry B i j + entry C i j * left e) ::
    make r.2.1 (fun i j => entry C i j * (right e - left e)) :: l.tail.tail.tail)

theorem cSubstitute {X : Type} [Primcodable X] {r : X → Raw} {e : X → ℕ}
    (hr : Computable r) (he : Computable e) : Computable fun x => substitute (r x) (e x) := by
  have l := snd.comp (snd.comp hr)
  have c (i : ℕ) := option_getD (list_getElem?.comp l (const i)) (const [])
  have u := Primrec.list_tail.to_comp.comp (Primrec.list_tail.to_comp.comp
    (Primrec.list_tail.to_comp.comp l))
  have n := fst.comp (snd.comp hr)
  have b := c 1
  have m := c 2
  refine (fst.comp hr).pair (n.pair (list_cons.comp (c 0) (list_cons.comp
    (cMake n (g := fun x i j => entry (((r x).2.2[1]?).getD []) i j +
      entry (((r x).2.2[2]?).getD []) i j * left (e x)) ?_)
    (list_cons.comp (cMake n (g := fun x i j => entry (((r x).2.2[2]?).getD []) i j *
      (right (e x) - left (e x))) ?_) u))))
  · unfold left
    fun_prop
  unfold right left
  fun_prop

theorem get_row (M : Mat n ℚ) (i j : Fin n) : entry (rowsOf M) i j = M i j := by
  simp only [entry,rowsOf,rowOf,List.getElem?_ofFn,dite_true,i.isLt,j.isLt,Fin.eta,Option.getD_some]

theorem make_rows (M : Mat n ℚ) {g : ℕ → ℕ → ℚ} (e : ∀ i j : Fin n, g i j = M i j) :
    make n g = rowsOf M := by
  simp only [make,tab_ofFn,rowsOf,rowOf,e]

theorem substitute_eq (P : Pair (d+1)) (e : ℕ) :
    substitute P.raw e = (P.rescale e).raw := by
  simp only [substitute,Pair.raw,List.ofFn_succ,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,List.tail_cons,Pair.rescale]
  congr 4
  · apply make_rows
    intro i j
    simp only [get_row,Matrix.map_apply,Aff.rescale]
  · congr 1
    · apply make_rows
      intro i j
      simp only [get_row,Matrix.map_apply,Aff.rescale,ite_true]

theorem computable {U : Masters} (h : Computable fun d => (U d).bits) :
    Computable (fun z : ℕ × ℕ => ((U z.1).rescale z.2).bits) := by
  refine (compSerialize.comp (cSubstitute (compParse.comp (h.comp fst)) snd)).of_eq fun z => ?_
  rw [Pair.parse,substitute_eq,Pair.serialize]

end Slabs

theorem effective_of_master {version : ∀ {p : ℕ}, Pair p → Prop}
    (stable : ∀ {d} {P : Pair (d+1)}, version P → ∀ e, version (P.rescale e))
    {U : Masters} (c : Computable fun d => (U d).bits)
    (h : ∀ d, Realizes (U d) (universalClosed d) ∧ version (U d)) :
    Effective U version :=
  ⟨c,Slabs.computable c,fun d => ⟨(h d).1,(h d).2,
    fun e => ⟨(U d).rescale_eval e,(h d).1.rescale e,stable (h d).2 e⟩⟩⟩

end SwitchingUES.Supplement
