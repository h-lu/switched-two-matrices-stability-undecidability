module

public import SwitchingUES.Proof.Parse

/-! Parsing variable-size lists of rational matrices, with a total default on malformed words. -/
@[expose] public noncomputable section

open FeedbackProof.Eff Computable
namespace SwitchingUES

abbrev Rows := List (List ℚ)
abbrev Tables := List Rows
abbrev Raw := ℕ × ℕ × Tables

def rowOf {n : ℕ} (r : Fin n → ℚ) := List.ofFn r
def rowsOf {n : ℕ} (A : Mat n ℚ) := List.ofFn fun j => rowOf (A j)
def Input.raw (a : Input) : Raw :=
  (a.modes, a.order, List.ofFn fun i => rowsOf (a.data i))

def readRows (n : ℕ) := readMany (readMany readQ n) n

def parse (b : Bits) : Raw :=
  let m := readN b
  let n := readN m.2
  (m.1, n.1, (readMany (readRows n.1) m.1 n.2).1)

@[fun_prop] theorem compParse : Computable parse := by
  have hn := compReadN.comp (snd.comp compReadN)
  refine (fst.comp compReadN).pair ((fst.comp hn).pair (fst.comp ?_))
  exact compReadMany (f := fun x => readRows (readN (readN x).2).1)
    (compReadMany (f := fun z : Bits × Bits => readMany readQ (readN (readN z.1).2).1)
      (compReadMany (f := fun _ => readQ) (compReadQ.comp snd)
        (by fun_prop) snd) (by fun_prop) snd)
    (fst.comp compReadN) (snd.comp hn)

def serializeRow (r : List ℚ) : Bits := (r.map ratBits).flatten
def serializeRows (a : Rows) : Bits := (a.map serializeRow).flatten
def serialize (a : Raw) : Bits :=
  natBits a.1 ++ natBits a.2.1 ++ (a.2.2.map serializeRows).flatten

@[fun_prop] theorem compSerialize : Computable serialize := by
  have cr : Computable serializeRow :=
    flatten (FeedbackProof.Eff.map (g := fun _ => ratBits) Computable.id (compRatBits.comp snd))
  have cm : Computable serializeRows :=
    flatten (FeedbackProof.Eff.map (g := fun _ => serializeRow) Computable.id (cr.comp snd))
  exact append (append (compNatBits.comp fst) (compNatBits.comp (fst.comp snd)))
    (flatten (FeedbackProof.Eff.map (g := fun _ => serializeRows) (snd.comp snd) (cm.comp snd)))

@[simp] theorem serialize_raw (a : Input) : serialize a.raw = a.bits := by
  simp [serialize,Input.raw,rowsOf,rowOf,serializeRows,serializeRow,List.map_ofFn,
    Function.comp_def,Input.bits]

private theorem read_list {Y : Type} {f : Bits → Y × Bits} {g : Y → Bits}
    {l : List Y} (h : ∀ y ∈ l, ∀ b, f (g y ++ b) = (y,b)) (b : Bits) :
    readMany f l.length ((l.map g).flatten ++ b) = (l,b) := by
  suffices ∀ acc : List Y,
      (readStep f)^[l.length] (acc,(l.map g).flatten ++ b) = (acc ++ l,b) by
    simpa [readMany] using this []
  induction l with
  | nil => simp
  | cons y l ih =>
    intro acc
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, List.flatten_cons,
      List.append_assoc]
    simp only [readStep,h y List.mem_cons_self]
    simpa [readStep] using ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (acc ++ [y])

theorem parse_bits (a : Input) : parse a.bits = a.raw := by
  rw [← serialize_raw a]
  simp only [parse,serialize,Input.raw,List.append_assoc,read_n]
  let t := List.ofFn fun i => rowsOf (a.data i)
  have h : ∀ M ∈ t, ∀ b, readRows a.order (serializeRows M ++ b) = (M,b) := by
    intro M hM b
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hM
    unfold readRows serializeRows
    have hm : (rowsOf (a.data i)).length = a.order := by simp [rowsOf]
    have rows : ∀ r ∈ rowsOf (a.data i), ∀ c,
        readMany readQ a.order (serializeRow r ++ c) = (r,c) := by
      intro r hr c
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      simpa [rowOf,serializeRow] using
        (read_list (l := rowOf (a.data i j)) (g := ratBits) (f := readQ)
          (fun y _ => read_q y) c)
    simpa only [hm] using read_list (g := serializeRow) rows b
  have r := read_list (g := serializeRows) h []
  rw [show t.length = a.modes by simp [t],List.append_nil] at r
  rw [r]

def fetch (t : Tables) (i j k : ℕ) : ℚ :=
  (((((t[i]?).getD [])[j]?).getD [])[k]?).getD 0

@[fun_prop] theorem compFetch {X : Type} [Primcodable X]
    {t : X → Tables} {i j k : X → ℕ} (ht : Computable t) (hi : Computable i)
    (hj : Computable j) (hk : Computable k) :
    Computable fun x => fetch (t x) (i x) (j x) (k x) := by unfold fetch; fun_prop

def realize (r : Raw) : Input :=
  ⟨max 1 r.1, max 1 r.2.1, by omega, by omega, fun i => Matrix.of fun j k =>
    fetch r.2.2 i j k⟩

theorem fetch_of {m n : ℕ} (A : Fin m → Mat n ℚ) (i : Fin m) (j k : Fin n) :
    fetch (List.ofFn fun a => rowsOf (A a)) i j k = A i j k := by
  simp only [fetch,rowsOf,rowOf,List.getElem?_ofFn,
    dite_true,i.isLt,j.isLt,k.isLt,Fin.eta,Option.getD_some]

theorem realize_raw (a : Input) : realize a.raw = a := by
  cases a with
  | mk m n hm hn A =>
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [realize,Input.raw]
        congr 1
        funext i
        ext j k
        exact fetch_of A i j k

def decodeInput (b : Bits) := realize (parse b)

@[simp] theorem decode_bits (a : Input) : decodeInput a.bits = a := by
  rw [decodeInput,parse_bits,realize_raw]

theorem tab_ofFn {Y : Type} (n : ℕ) (f : ℕ → Y) :
    tab n f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp [tab]

def trim (r : Raw) : Raw :=
  let m := max 1 r.1
  let n := max 1 r.2.1
  (m,n,tab m (fun i => tab n fun j => tab n fun k => fetch r.2.2 i j k))

private theorem compTables {X : Type} [Primcodable X] {m n : X → ℕ} {t : X → Tables}
    (cm : Computable m) (cn : Computable n) (ct : Computable t) :
    Computable fun x => tab (m x) fun i => tab (n x)
      fun j => tab (n x) fun k => fetch (t x) i j k := by
  refine table cm (g := fun x i => tab (n x)
    fun j => tab (n x) fun k => fetch (t x) i j k) ?_
  refine table (X := X × ℕ) (Y := List ℚ) (u := fun z => n z.1) (cn.comp fst) (g := fun z j => tab (n z.1)
    fun k => fetch (t z.1) z.2 j k) ?_
  refine table (X := (X × ℕ) × ℕ) (Y := ℚ) (u := fun z => n z.1.1) (cn.comp (fst.comp fst))
    (g := fun z k => fetch (t z.1.1) z.1.2 z.2 k) ?_
  exact compFetch (ct.comp (fst.comp (fst.comp fst)))
    (snd.comp (fst.comp fst)) (snd.comp fst) snd

@[fun_prop] theorem compTrim : Computable trim := by
  have cm : Computable fun r : Raw => max 1 r.1 := natMax (const 1) fst
  have cn : Computable fun r : Raw => max 1 r.2.1 := natMax (const 1) (fst.comp snd)
  exact cm.pair (cn.pair (compTables cm cn (snd.comp snd)))

theorem trim_eq (r : Raw) : trim r = (realize r).raw := by
  simp only [trim,tab_ofFn,realize,Input.raw,rowsOf,rowOf]
  rfl

@[fun_prop] theorem compDecodeRaw : Computable fun b => (decodeInput b).raw :=
  (compTrim.comp compParse).of_eq fun b => trim_eq (parse b)

@[fun_prop] theorem compDecodeBits : Computable fun b => (decodeInput b).bits :=
  (compSerialize.comp compDecodeRaw).of_eq fun _ => serialize_raw _

theorem validInput : ComputablePred (fun b => ∃ a : Input, a.bits = b) :=
  (eq compDecodeBits Computable.id).of_eq fun b => by
    exact ⟨fun h => ⟨_,h⟩, by rintro ⟨a,rfl⟩; simp⟩

theorem validDyadic : ComputablePred (fun b => ∃ q : {q : ℚ // InteriorDyadic q},
    ratBits q.val = b) := by
  refine (FeedbackProof.Eff.and (pull compDyadic (fst.comp compReadQ))
    (eq (compRatBits.comp (fst.comp compReadQ)) Computable.id)).of_eq fun b => ?_
  constructor
  · rintro ⟨h,e⟩
    exact ⟨⟨_,h⟩,e⟩
  rintro ⟨⟨q,hq⟩,rfl⟩
  have h : readQ (ratBits q) = (q,[]) := by simpa using read_q q []
  simp [h,hq]

end SwitchingUES
