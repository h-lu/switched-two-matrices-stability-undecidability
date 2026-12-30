module

public import SwitchingSupplement.Proof.Certificates
public import SwitchingSupplement.Proof.Eliminate

/-! Uniform finite templates span the entire real homogeneous component. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.PolyLyap


open MvPolynomial FeedbackProof FeedbackProof.Eff Computable

abbrev Word (n : ℕ) := List (Fin n)

def words (n : ℕ) : ℕ → List (Word n)
  | 0 => [[]]
  | d+1 => (List.finRange n).flatMap (fun i => (words n d).map (List.cons i))

variable {n d : ℕ}

theorem mem_words {w : Word n} : w ∈ words n d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words,List.mem_flatMap,ih]

theorem nodup_words (n d : ℕ) : (words n d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map (by intro a b h; exact (List.cons.inj h).2),
      List.Pairwise.imp ?_ (List.nodup_finRange n)⟩
    intro i j h w hi hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,e⟩ := List.mem_map.mp hj
    exact h (List.cons.inj e).1.symm

def product (w : Word n) : Poly n := (w.map X).prod

theorem product_hom (w : Word n) : (product w).IsHomogeneous w.length := by
  induction w with
  | nil => exact isHomogeneous_one _ _
  | cons i l ih =>
    rw [show product (i::l) = X i * product l from rfl,List.length_cons,Nat.add_comm]
    exact (isHomogeneous_X _ _).mul ih

def poly (d : ℕ) (a : Word n → ℝ) : Poly n :=
  ∑ w ∈ (words n d).toFinset, C (a w) * product w

theorem poly_hom (d : ℕ) (a : Word n → ℝ) : (poly d a).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro w hw
  have hx := (isHomogeneous_C _ (a w)).mul (product_hom w)
  rwa [zero_add,mem_words.mp (List.mem_toFinset.mp hw)] at hx

def spell (r : Fin n →₀ ℕ) := r.support.toList.flatMap (fun i => List.replicate (r i) i)

theorem spell_length (r : Fin n →₀ ℕ) : (spell r).length = Finsupp.weight (1 : Fin n → ℕ) r := by
  rw [spell,List.length_flatMap]
  simp only [List.length_replicate,Finsupp.weight_apply,Finsupp.sum,Pi.one_apply,smul_eq_mul,mul_one]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem product_spell (r : Fin n →₀ ℕ) :
    product (spell r) = r.prod fun i a => X i ^ a := by
  rw [product,spell,List.map_flatMap]
  simp only [List.map_replicate,List.flatMap_def,List.prod_flatten,
    List.map_map,Function.comp_def,List.prod_replicate,Finsupp.prod]
  rw [← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem represents {V : Poly n} (h : V.IsHomogeneous d) : ∃ a, poly d a = V := by
  let c := fun w => ∑ r ∈ V.support, if spell r = w then V.coeff r else 0
  refine ⟨c,?_⟩
  conv_rhs => rw [V.as_sum]
  unfold poly c
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have e : spell r ∈ (words n d).toFinset :=
    List.mem_toFinset.mpr (mem_words.mpr ((spell_length _).trans (h (mem_support_iff.mp hr))))
  rw [Finset.sum_eq_single_of_mem (spell r) e]
  · rw [ite_eq_left rfl,product_spell,monomial_eq]
  intro w _ hw
  simp [hw.symm]

@[fun_prop] theorem cWords {Z : Type} [Primcodable Z] (n : ℕ)
    {d : Z → ℕ} (h : Computable d) : Computable fun z => words n (d z) := by
  apply Eff.recur (a := fun _ => words n)
    (step := fun t => (List.finRange n).flatMap (fun i => t.2.2.map (List.cons i)))
    h (const (words n 0)) _ (fun _ _ => rfl)
  apply Eff.flatMap (const (List.finRange n))
    (g := fun (t : Z × ℕ × List (Word n)) i => t.2.2.map (List.cons i))
  apply Eff.map (snd.comp (snd.comp fst)) (g := fun (t : (Z × ℕ × List (Word n)) × Fin n) =>
    List.cons t.2)
  fun_prop

end SwitchingUES.Supplement.PolyLyap
