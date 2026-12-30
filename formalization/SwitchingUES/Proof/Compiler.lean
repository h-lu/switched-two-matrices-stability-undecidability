module

public import SwitchingUES.Proof.Binary
public import Mathlib.Tactic.NormNum

/-! Compiling the halting reduction and specializing the rational template. -/
@[expose] public noncomputable section

open FeedbackProof.Eff Computable
open Nat.Partrec (Code)
namespace SwitchingUES

-- The compiler builds syntax without running the computation.
theorem compileIndex : Primrec (fun p => (boxProgram p).encodeCode) := by
  rw [← Code.encodeCode_eq]
  exact Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const Code.zero)
    (Code.primrec₂_comp.comp Primrec.fst (Code.primrec_const.comp Primrec.snd)))

-- A successful output is always 0. A program that never halts prints nothing.
theorem boxOutput (p : Code × ℕ) (j value : ℕ) :
    value ∈ (boxProgram p).eval j ↔ (p.1.eval p.2).Dom ∧ value = 0 := by
  change value ∈ (((Code.const p.2).eval j).bind (fun u => p.1.eval u)).bind
    (fun _ => Part.some 0) ↔ _
  rw [Code.eval_const, Part.bind_some, Part.mem_bind_iff]
  simp [Part.dom_iff_mem]

-- Recover the program by its slab index. The dovetailed, bounded evaluations
-- of that program produce precisely one distinct record on halting, none otherwise.
theorem enumerateBox (p : Code × ℕ) (value : ℕ) :
    (∃ j k, value ∈ Code.evaln k (Code.ofNatCode (boxProgram p).encodeCode) j) ↔
      (p.1.eval p.2).Dom ∧ value = 0 := by
  rw [← Code.encodeCode_eq, ← Code.ofNatCode_eq, Denumerable.ofNat_encode]
  simp only [← Code.evaln_complete, boxOutput, exists_const]

-- Obtain an actual program for any computably enumerable predicate.
theorem ceSource (S : ℕ → Prop) (h : REPred S) :
    ∃ c : Code, ∀ i, S i ↔ (c.eval i).Dom := by
  have rep := Partrec.map h (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp rep)
  refine ⟨c, fun i => ?_⟩
  rw [hc]
  change S i ↔ ∃ _ : S i, True
  simp

-- The precise (4.1) to (4.2) arithmetic for arbitrary indices, including e = 0.
theorem slabMidpoint (e : ℕ) :
    let q : ℚ := 5 / 2 ^ (e + 3)
    q = (1 / 2 ^ (e+1) + 3 / 2 ^ (e+2)) / 2 ∧ InteriorDyadic q := by
  dsimp only
  constructor
  · rw [pow_add, pow_add, pow_add]
    field_simp
    ring
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_, e+3, ?_⟩
  · exact lt_of_lt_of_le (show (5:ℚ) < 2^3 by norm_num)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  · have h : (5 : ℕ).Coprime 2 := by decide
    have h' : (5 : ℤ).natAbs.Coprime ((2 : ℤ)^(e+3)).natAbs := by
      simpa using h.pow_right (e+3)
    have hden := Rat.den_div_eq_of_coprime (by positivity) h'
    apply Nat.cast_injective (R := ℤ)
    simpa only [Int.cast_ofNat, Int.cast_pow, Nat.cast_pow, Nat.cast_ofNat] using hden

theorem legalMidpoint (p : Code × ℕ) : InteriorDyadic (midpoint p) :=
  (slabMidpoint (boxProgram p).encodeCode).2

-- A change of coefficient field must preserve every entry, including the special one.
theorem realization (L : Line) (q : ℚ) : (L.input q).real = L.pair (q : ℝ) := by
  change (fun i : Fin 2 => (L.pair q i).map (fun r => (r : ℝ))) = L.pair (q : ℝ)
  funext i
  ext j k
  by_cases hi : i = 0
  · simp [Line.pair, hi]
  · by_cases hs : j = L.row ∧ k = L.col <;>
      simp [Line.pair, hi, hs]


theorem cMidpoint : Computable midpoint :=
  qDiv (const 5) (qPow (const 2) (natAdd compileIndex.to_comp (const 3)))

theorem cParamBits : Computable (fun p => ratBits (midpoint p)) :=
  compRatBits.comp cMidpoint

private theorem encodeTuple {X : Type} [Primcodable X] {n : ℕ}
    (f : X → Fin n → Bits) (hf : ∀ i, Computable fun x => f x i) :
    Computable fun x => (List.ofFn (f x)).flatten := by
  induction n with
  | zero => simpa using (const (α := X) ([] : Bits))
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons]
    exact append (hf 0) (ih (fun x i => f x i.succ) (fun i => hf i.succ))

theorem Line.cBits (L : Line) : Computable (fun q : ℚ => (L.input q).bits) := by
  unfold Input.bits
  dsimp only [Line.input]
  refine append (const _) (encodeTuple _ (fun i => encodeTuple _ fun j => encodeTuple _ fun k => ?_))
  apply compRatBits.comp
  by_cases hi : i = 0
  · simp [Line.pair,hi]
    fun_prop
  by_cases hs : j = L.row ∧ k = L.col <;> simp [Line.pair,hi,hs] <;> fun_prop

theorem Line.cListBits (L : Line) : Computable (fun p => (L.input (midpoint p)).bits) :=
  L.cBits.comp cMidpoint

end SwitchingUES
