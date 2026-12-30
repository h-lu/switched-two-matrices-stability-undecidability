module

public import SwitchingSupplement.Proof.Pseudo

/-! Finite partitions by polynomial sign tests, with rational outputs on active clauses. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.QE


open FeedbackProof FeedbackProof.Eff Computable

abbrev Chart := List (ℚ × Clause RP)
def sign (v : Env) (p : RP) := sg (ev v p)
def Active (v : Env) (l : Chart) (q : ℚ) := ∃ c, (q,c) ∈ l ∧ Holds (sign v) c
def Shows (v : Env) (l : Chart) (q : ℚ) := ∀ r, Active v l r ↔ r = q

def fixed (q : ℚ) : Chart := [(q,[])]

def attachTest (a : Bool × RP) (l : Chart) : Chart :=
  l.map fun b => (b.1,a::b.2)

def fork (p : RP) (yes no : Chart) :=
  attachTest (true,p) yes ++ (attachTest (false,p) no ++ attachTest (false,opp p) no)

def signChart (p : RP) :=
  attachTest (true,p) (fixed 0) ++ (attachTest (false,p) (fixed 1) ++ attachTest (false,opp p) (fixed (-1)))

def combine (f : ℚ × ℚ → ℚ) (l r : Chart) : Chart :=
  l.flatMap (fun a => r.map (fun b => (f (a.1,b.1),a.2++b.2)))

def addC := combine (fun t => t.1+t.2)
def subC := combine (fun t => t.1-t.2)
def mulC := combine (fun t => t.1*t.2)

theorem holds_cons {α : Type} (s : α → ℚ) (r : Bool × α) (c : Clause α) :
    Holds s (r::c) ↔ s r.2 = (if r.1 then 0 else 1) ∧ Holds s c := by simp [Holds]

theorem holds_append {α : Type} (s : α → ℚ) (c d : Clause α) :
    Holds s (c++d) ↔ Holds s c ∧ Holds s d := by simp [Holds,or_imp,forall_and]

variable {v : Env} {p : RP} {l r : Chart} {a b : ℚ}

theorem active_append : Active v (l++r) a ↔ Active v l a ∨ Active v r a := by
  simp only [Active,List.mem_append,or_and_right,exists_or]

theorem active_attachTest {u : Bool × RP} :
    Active v (attachTest u l) a ↔ sign v u.2 = (if u.1 then 0 else 1) ∧ Active v l a := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨⟨q,d⟩,hd,e⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(holds_cons _ _ _).mp h |>.1,_,hd,(holds_cons _ _ _).mp h |>.2⟩
  rintro ⟨u',d,hd,h⟩
  exact ⟨_,List.mem_map.mpr ⟨_,hd,rfl⟩,(holds_cons _ _ _).mpr ⟨u',h⟩⟩

theorem shows_fixed : Shows v (fixed a) a := by
  intro r
  simp [Active,fixed,Holds]

theorem shows_sign : Shows v (signChart p) (sign v p) := by
  intro r
  simp only [signChart,active_append,active_attachTest,shows_fixed r,sign,ite_true,
    Bool.false_eq_true,ite_false,ev_opp,sg_eq_zero,sg_eq_one]
  rcases lt_trichotomy (ev v p) 0 with h|h|h
  · simp [sg_neg h,h,h.not_gt,h.ne]
  · simp [h]
  simp [sg_pos h,h,h.ne',h.not_gt]

theorem shows_fork {q : ℚ} (yes : ev v p = 0 → Shows v l q)
    (no : ev v p ≠ 0 → Shows v r q) : Shows v (fork p l r) q := by
  intro t
  simp only [fork,active_append,active_attachTest,sign,ite_true,Bool.false_eq_true,
    ite_false,ev_opp,sg_eq_zero,sg_eq_one]
  rcases lt_trichotomy (ev v p) 0 with h|h|h
  · simp [h,h.not_gt,h.ne,no h.ne t]
  · simp [h,yes h t]
  simp [h,h.ne',h.not_gt,no h.ne' t]

theorem Shows.comp (f : ℚ × ℚ → ℚ) (h : Shows v l a) (g : Shows v r b) :
    Shows v (combine f l r) (f (a,b)) := by
  intro q
  constructor
  · rintro ⟨c,hc,hs⟩
    obtain ⟨⟨u,x⟩,hu,hx⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨w,y⟩,hw,e⟩ := List.mem_map.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨m,n⟩ := (holds_append _ _ _).mp hs
    rw [(h u).mp ⟨x,hu,m⟩,(g w).mp ⟨y,hw,n⟩]
  rintro rfl
  obtain ⟨x,hx,u⟩ := (h a).mpr rfl
  obtain ⟨y,hy,w⟩ := (g b).mpr rfl
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,(holds_append _ _ _).mpr ⟨u,w⟩⟩

theorem Shows.add (h : Shows v l a) (g : Shows v r b) : Shows v (addC l r) (a+b) :=
  h.comp _ g
theorem Shows.sub (h : Shows v l a) (g : Shows v r b) : Shows v (subC l r) (a-b) :=
  h.comp _ g
theorem Shows.mul (h : Shows v l a) (g : Shows v r b) : Shows v (mulC l r) (a*b) :=
  h.comp _ g

section
variable {Z : Type} [Primcodable Z] {u w : Z → Chart} {k : Z → RP}

@[fun_prop] theorem cFixed {a : Z → ℚ} (ha : Computable a) : Computable fun z => fixed (a z) := by
  unfold fixed; fun_prop

@[fun_prop] theorem cPrefix {a : Z → Bool × RP} (ha : Computable a) (h : Computable u) :
    Computable fun z => attachTest (a z) (u z) := by
  apply Eff.map h (g := fun z b => (b.1,a z::b.2))
  fun_prop

@[fun_prop] theorem cFork (hk : Computable k) (h : Computable u) (g : Computable w) :
    Computable fun z => fork (k z) (u z) (w z) := by unfold fork; fun_prop

@[fun_prop] theorem cSignChart (hk : Computable k) :
    Computable fun z => signChart (k z) := by unfold signChart; fun_prop

theorem cCombine {f : ℚ × ℚ → ℚ} (hf : Computable f) (h : Computable u) (g : Computable w) :
    Computable fun z => combine f (u z) (w z) := by
  apply Eff.flatMap h (g := fun z a => (w z).map (fun b => (f (a.1,b.1),a.2++b.2)))
  apply Eff.map (g.comp fst) (g := fun (t : Z × ℚ × Clause RP) (b : ℚ × Clause RP) =>
    (f (t.2.1,b.1),t.2.2++b.2))
  fun_prop

@[fun_prop] theorem cAddC (h : Computable u) (g : Computable w) :
    Computable fun z => addC (u z) (w z) := cCombine (qAdd fst snd) h g

@[fun_prop] theorem cSubC (h : Computable u) (g : Computable w) :
    Computable fun z => subC (u z) (w z) := cCombine (qSub fst snd) h g

@[fun_prop] theorem cMulC (h : Computable u) (g : Computable w) :
    Computable fun z => mulC (u z) (w z) := cCombine (qMul fst snd) h g

end

end SwitchingUES.Supplement.QE
