module

public import SwitchingUES.Proof.Binary

/-! A total reader. Each round-trip lemma works for every following string. -/
@[expose] public noncomputable section

open FeedbackProof.Eff Computable
namespace SwitchingUES

def readN (b : Bits) : ℕ × Bits :=
  let n := (b.takeWhile id).length
  let t := (b.dropWhile id).tail
  ((t.take n).foldr Nat.bit 0, t.drop n)

private theorem unary (n : ℕ) (b : Bits) :
    ((List.replicate n true ++ false :: b).takeWhile id).length = n ∧
    (List.replicate n true ++ false :: b).dropWhile id = false :: b := by
  induction n <;> simp_all [List.replicate_succ]

private theorem digits_inverse (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits]; rfl
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, List.foldr_cons, ih]

@[simp] theorem read_n (n : ℕ) (b : Bits) : readN (natBits n ++ b) = (n,b) := by
  simp only [readN,natBits,List.append_assoc,List.cons_append,List.nil_append,
    (unary _ _).1,(unary _ _).2,List.tail_cons,List.take_left,List.drop_left,digits_inverse]

@[fun_prop] theorem compReadN : Computable readN := by
  have c : Computable fun b : Bits => (b.takeWhile id).length :=
    len (Primrec.list_takeWhile Primrec.id).to_comp
  have d : Computable fun b : Bits => (b.dropWhile id).tail :=
    Primrec.list_tail.to_comp.comp (Primrec.list_dropWhile Primrec.id).to_comp
  have k : Computable fun x : Bits × Bool × ℕ => Nat.bit x.2.1 x.2.2 := by
    have h : Computable fun x : Bits × Bool × ℕ =>
        if x.2.1 then 2*x.2.2+1 else 2*x.2.2 := by fun_prop
    exact h.of_eq fun ⟨_,b,_⟩ => by cases b <;> rfl
  exact (FeedbackProof.Eff.foldr (g := fun _ => Nat.bit) (Primrec.list_take.to_comp.comp c d)
    (const 0) k).pair (Primrec.list_drop.to_comp.comp c d)

def readQ (b : Bits) : ℚ × Bits :=
  let a := readN b.tail
  let d := readN a.2
  (signedValue b.headI a.1 d.1, d.2)

@[simp] theorem read_q (q : ℚ) (b : Bits) : readQ (ratBits q ++ b) = (q,b) := by
  simp [readQ,ratBits,Rat.num_neg,signed_eq]

@[fun_prop] theorem compReadQ : Computable readQ := by
  have ha := compReadN.comp (Primrec.list_tail (α := Bool)).to_comp
  have hd := compReadN.comp (snd.comp ha)
  exact (compSigned Primrec.list_headI.to_comp (fst.comp ha) (fst.comp hd)).pair (snd.comp hd)

variable {Y : Type}

def readStep (f : Bits → Y × Bits) (t : List Y × Bits) : List Y × Bits :=
  (t.1 ++ [(f t.2).1], (f t.2).2)

def readMany (f : Bits → Y × Bits) (n : ℕ) (b : Bits) : List Y × Bits :=
  (readStep f)^[n] ([],b)

@[fun_prop] theorem compReadMany {X : Type} [Primcodable X] [Primcodable Y]
    {f : X → Bits → Y × Bits} {u : X → ℕ} {v : X → Bits}
    (hf : Computable fun x : X × Bits => f x.1 x.2)
    (hu : Computable u) (hv : Computable v) :
    Computable fun x => readMany (f x) (u x) (v x) := by
  let step (z : X × ℕ × List Y × Bits) := readStep (f z.1) z.2.2
  have c := hf.comp (fst.pair (snd.comp (snd.comp (snd (α := X) (β := ℕ × List Y × Bits)))))
  have hs : Computable step :=
    (append (fst.comp (snd.comp snd)) (cons (fst.comp c) (const []))).pair (snd.comp c)
  exact recur (a := fun x n => readMany (f x) n (v x)) hu ((const []).pair hv) hs
    fun x n => Function.iterate_succ_apply' _ _ _

end SwitchingUES
