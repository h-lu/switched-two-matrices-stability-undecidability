module

public import SwitchingSupplement.Proof.Choice

/-! Uniform finite tensor indices and their coordinates. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


open FeedbackProof FeedbackProof.Eff Computable
variable {X A : Type} [Context X] [Named A] {I : X → Type} [∀ x, Named (I x)]
  {k : ℕ} {n : X → ℕ}

def labels (v : Fin k → A) := List.ofFn (fun i => name (v i))

instance names : Named (Fin k → A) where
  name v := Encodable.encode (labels v)
  inj := fun _ _ h => funext fun i => Named.inj (congrFun
    (List.ofFn_injective (Encodable.encode_injective h)) i)

theorem M.labels {v : (x : X) → Fin (n x) → I x} (h : M v) :
    C fun x => Uniform.labels (v x) :=
  (h.run.lift (Programs.cRead (X := List ℕ))).congr fun _ => Programs.read_encode _

theorem M.entry {v : (x : X) → Fin (n x) → I x} (h : M v)
    {i : (x : X) → Fin (n x)} (hi : M i) : M fun x => v x (i x) := by
  apply C.congr ((h.labels.get hi.val).getD (C.const 0))
  intro x
  simp [Uniform.labels,(i x).isLt]

theorem M.ofFn {v : (x : X) → Fin (n x) → I x} (hn : C n)
    (hv : M fun z : Σ x, Fin (n x) => v z.1 z.2) : M v :=
  (hn.ofFn (g := fun x j => name (v x j)) hv.run).code

theorem M.cons {v : (x : X) → Fin (n x) → I x} {i : ∀ x, I x} (hi : M i) (h : M v) :
    M fun x => Fin.cons (α := fun _ => I x) (i x) (v x) := by
  refine (hi.run.cons h.labels).code.congr ?_
  intro x
  change _ = Encodable.encode (Uniform.labels _)
  simp [Uniform.labels,List.ofFn_succ]

theorem M.put {w : (x : X) → Fin (n x) → I x} (h : M w) (hn : C n)
    {j : (x : X) → Fin (n x)} {u : ∀ x, I x} (hj : M j) (hu : M u) :
    M fun x => Function.update (w x) (j x) (u x) := by
  apply M.ofFn hn
  have r := base (I := fun x => Fin (n x))
  refine (((index.eq (hj.restrict r)).choose (hu.restrict r).run
    ((h.restrict r).entry index).run)).congr ?_
  rintro ⟨x,i⟩
  by_cases h : i = j x <;> simp [h]

def words (l : List A) : (m : ℕ) → List (Fin m → A)
  | 0 => [Fin.elim0]
  | m+1 => l.flatMap fun j => (words l m).map fun w => Fin.cons (α := fun _ => A) j w

omit [Named A] in
theorem exists_word {l : List A} (hl : ∀ i, i ∈ l) (w : Fin k → A) : w ∈ words l k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ k ih => exact List.mem_flatMap.mpr ⟨w 0,hl _,List.mem_map.mpr
      ⟨Fin.tail w,ih _,Fin.cons_self_tail w⟩⟩

def extendWords (l : List ℕ) (u : List (List ℕ)) := l.flatMap fun a => u.map (a :: ·)

theorem cExt : Computable₂ extendWords :=
  (Eff.flatMap fst (g := fun (t : List ℕ × List (List ℕ)) a => t.2.map (a :: ·))
    (Eff.map (snd.comp fst) (g := fun t w => t.2 :: w)
      (Eff.cons (snd.comp fst) snd))).to₂

theorem cover_words (l : List A) (m : ℕ) :
    (words l (m+1)).map labels = extendWords (l.map name) ((words l m).map labels) := by
  simp [words,extendWords,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
    labels,List.ofFn_succ]

theorem Listed.power (h : Listed I) (hn : C n) : Listed fun x => Fin (n x) → I x := by
  obtain ⟨l,hl,e⟩ := h
  refine ⟨fun x => words (l x) (n x),?_,fun x w => exists_word (e x) w⟩
  obtain ⟨u,cu,hu⟩ := hl
  dsimp only at hu
  obtain ⟨m,cm,hm⟩ := hn
  let v (x : ℕ) (r : ℕ) : List (List ℕ) := (extendWords (u x))^[r] [[]]
  have c := Eff.recur (a := v) (step := fun t => extendWords (u t.1) t.2.2)
    cm (const _) (cExt.comp (cu.comp fst) (snd.comp snd)) (fun _ _ => Function.iterate_succ_apply' ..)
  have eq (x : X) (k : ℕ) : v (input x) k = (words (l x) k).map labels := by
    induction k with
    | zero => simp [v,words,labels]
    | succ k ih =>
      rw [cover_words,← ih,← hu]; exact Function.iterate_succ_apply' ..
  refine ⟨_,Eff.map c (g := fun _ => Encodable.encode) (Computable.encode.comp snd),fun x => ?_⟩
  rw [hm,eq,List.map_map]
  rfl

end SwitchingUES.Supplement.Uniform
