module

public import SwitchingSupplement.Proof.Trials

/-! A reversible comparison register. The old flag is recorded at each restart. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers

abbrev Cmd := Option (Option (Bool × Bool))

def clear : Cmd := none
def finish : Cmd := some none
def load (b : Bool) : Cmd := some (some (false,b))
def test (b : Bool) : Cmd := some (some (true,b))

def Do (P : Bool → I → Prop) (f : Bool) (x y : I) : Cmd → Prop
  | none => y = stamp false x
  | some none => x = stamp true y
  | some (some (false,b)) => ∃ u, x = stamp f u ∧ y = stamp f (up b u)
  | some (some (true,b)) => ∃ u, x = stamp f u ∧
      (y = stamp f u ∨ (P b u ∧ y = stamp true u))

variable {p : ℕ} {s : Point p} {f b : Bool} {x y z : I} {c : Cmd}

theorem Do.undo {P : Bool → I → Prop} (h : Do P f x z c) (k : Do P f y z c) : x = y := by
  rcases c with _|_|⟨_|_,a⟩
  · exact stamp_inj false ((show z = stamp false x from h).symm.trans k)
  · exact (show x = stamp true z from h).trans (Eq.symm k)
  · obtain ⟨u,rfl,h⟩ := h
    obtain ⟨w,rfl,k⟩ := k
    rw [up_inj a (stamp_inj f (h.symm.trans k))]
  obtain ⟨u,rfl,h|⟨_,h⟩⟩ := h <;> obtain ⟨w,rfl,k|⟨_,k⟩⟩ := k <;>
    rw [(stamp_eq.mp (h.symm.trans k)).2]

def Acts (s : Point p) (c : Cmd) (x y : I) := ∃ f, Do (Guard s) f x y c

def Seq (s : Point p) : List Cmd → I → I → Prop
  | [], x, y => x = y
  | c::l, x, y => ∃ z, Acts s c x z ∧ Seq s l z y

@[simp] theorem seq_append (l r : List Cmd) : Seq s (l++r) x y ↔
    ∃ z, Seq s l x z ∧ Seq s r z y := by
  induction l generalizing x with
  | nil => simp [Seq]
  | cons a l ih =>
    simp only [List.cons_append,Seq,ih]
    constructor
    · rintro ⟨u,h,v,g,k⟩; exact ⟨_,⟨u,h,g⟩,k⟩
    · rintro ⟨u,⟨v,h,g⟩,k⟩; exact ⟨v,h,_,g,k⟩

@[simp] theorem single (c : Cmd) : Seq s [c] x y ↔ Acts s c x y := by simp [Seq]

theorem clear_eq : Acts s clear x y ↔ y = stamp false x := by simp [Acts,clear,Do]

theorem finish_eq : Acts s finish x y ↔ x = stamp true y := by simp [Acts,finish,Do]

theorem load_eq : Acts s (load b) (stamp f x) y ↔ y = stamp f (up b x) := by
  constructor
  · rintro ⟨a,u,h,g⟩
    obtain ⟨rfl,rfl⟩ := stamp_eq.mp h
    exact g
  exact fun h => ⟨f,x,rfl,h⟩

theorem test_eq : Acts s (test b) (stamp f x) y ↔
    y = stamp f x ∨ Guard s b x ∧ y = stamp true x := by
  constructor
  · rintro ⟨a,u,h,g⟩
    obtain ⟨rfl,rfl⟩ := stamp_eq.mp h
    exact g
  exact fun h => ⟨f,x,rfl,h⟩

def place (w : List Bool) := w.reverse.map load

theorem place_eq (w : List Bool) :
    Seq s (place w) (stamp f x) y ↔ y = stamp f (loadBits w x) := by
  induction w generalizing y with
  | nil => simp [place,loadBits,Seq,eq_comm]
  | cons b w ih =>
    rw [show place (b::w) = place w ++ [load b] by simp [place],seq_append]
    simp only [ih,single,exists_eq_left, load_eq]
    rfl

def tryOne (a : Test) := place a.2 ++ [test a.1.2.1]
def execute (l : List Test) := l.flatMap tryOne

theorem compare (a : Test) :
    Seq s (tryOne a) (stamp f x) y ↔
    y = stamp f (loadBits a.2 x) ∨
      Guard s a.1.2.1 (loadBits a.2 x) ∧ y = stamp true (loadBits a.2 x) := by
  simp only [tryOne,seq_append,place_eq,single,exists_eq_left,test_eq]

theorem skip (s : Point p) (l : List Test) (f : Bool) (x : I) :
    ∃ y, Seq s (execute l) (stamp f x) (stamp f y) := by
  induction l generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons a l ih =>
    obtain ⟨y,hy⟩ := ih (loadBits a.2 x)
    exact ⟨y,(seq_append _ _).mpr ⟨_,(compare a).mpr (.inl rfl),hy⟩⟩

def stage (l : List Test) := clear :: (execute l ++ [finish])

variable {d : ℕ} {t : Point (d+1)} {l : List Test}

theorem Good.run (h : Good t l) (x : I) : ∃ y, Seq t (stage l) x y := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  obtain ⟨z,hz⟩ := skip t l false x
  obtain ⟨y,hy⟩ := skip t r true (loadBits a.2 z)
  have step := (compare (s := t) (f := false) a).mpr (.inr ⟨h z,rfl⟩)
  refine ⟨y,_,clear_eq.mpr rfl,(seq_append _ _).mpr ⟨_,?_,(single _).mpr (finish_eq.mpr rfl)⟩⟩
  rw [execute,List.flatMap_append,List.flatMap_cons]
  exact (seq_append _ _).mpr ⟨_,hz,(seq_append _ _).mpr ⟨_,step,hy⟩⟩

theorem Bad.stuck (h : Bad t l) (x y : I) : ¬ Seq t (stage l) x y := by
  have aux (a z : I) (g : Seq t (execute l) (stamp false a) z) : ∃ u, z = stamp false u := by
    induction l generalizing a with
    | nil => exact ⟨a,Eq.symm g⟩
    | cons b l ih =>
      obtain ⟨w,h₁,h₂⟩ := (seq_append _ _).mp g
      have eq := ((compare _).mp h₁).resolve_right (fun e => h _ (.head _) a e.1)
      subst w
      exact ih (fun _ ht => h _ (.tail _ ht)) _ h₂
  rintro ⟨z,hz,he⟩
  obtain rfl := clear_eq.mp hz
  obtain ⟨w,h₁,h₂⟩ := (seq_append _ _).mp he
  obtain ⟨u,rfl⟩ := aux _ _ h₁
  exact Bool.false_ne_true (stamp_eq.mp (finish_eq.mp ((single _).mp h₂))).1

end SwitchingUES.Supplement.Scanner
