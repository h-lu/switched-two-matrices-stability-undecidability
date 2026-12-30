module

public import SwitchingSupplement.Proof.Opcode

/-! Halting is a restart boundary. A reserved history marker separates restarts from all original simulator steps. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Scanner


open Registers Turing PartrecToTM2

def ready (u : Prog) : Ctrl u := some (some (initial u),none)
def done (u : Prog) : Ctrl u := some (none,none)

def resumed (u : Prog) (c : Cmd) (f : Bool) (h : I) :=
  stamp (ready u) (stamp (none : Rule u) (stamp (c,f) h))

def Restart (u : Prog) (P : Bool → I → Prop) (w z : Work) :=
  ∃ c f h, w.tag = stamp (done u) h ∧ z.tag = resumed u c f h ∧
    w.data = write c z.data ∧ Do P f w.x z.x c

def Step (u : Prog) (q : ℝ) (P : Bool → I → Prop) (w z : Work) :=
  Registers.step u q w z ∨ Restart u P w z

variable {u : Prog} {P : Bool → I → Prop} {q : ℝ} {w y z : Work} {p : ℕ} {s : Point p}

theorem Restart.undo (h : Restart u P w z) (g : Restart u P y z) : w = y := by
  obtain ⟨c,f,a,hw,hz,he,b⟩ := h
  obtain ⟨d,k,r,hy,hz',he',b'⟩ := g
  have e := stamp_eq.mp (stamp_inj (none : Rule u) (stamp_inj (ready u) (hz.symm.trans hz')))
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := And.intro (Prod.mk.inj e.1) e.2
  cases w; cases y
  exact (Work.mk.injEq ..).mpr ⟨hw.trans hy.symm,b.undo b',he.trans he'.symm⟩

theorem no_overlap (h : Registers.step u q w z) (g : Restart u P y z) : False := by
  obtain ⟨r,b,_,e,_⟩ := h
  obtain ⟨c,f,a,_,k,_⟩ := g
  obtain ⟨he,hb⟩ := stamp_eq.mp (e.symm.trans k)
  obtain rfl := (stamp_eq.mp hb).1
  contradiction

def engine (u : Prog) (q : ℝ) (P : Bool → I → Prop) : Machine Work where
  start := start u
  step := Step u q P
  start_inj := start_inj u
  undo := by
    rintro _ _ _ (a | a) (b | b)
    · exact step_undo a b
    · exact (no_overlap a b).elim
    · exact (no_overlap b a).elim
    · exact a.undo b

theorem fromScan {j : ℕ} (hw : Scan u j w) (h : Step u q P w z) : Registers.step u q w z := by
  refine h.resolve_right ?_
  rintro ⟨_,_,_,ht,_⟩
  obtain ⟨a,ha⟩ := hw.1
  have := (stamp_eq.mp (ha.symm.trans ht)).1
  contradiction

theorem fromDisplay {c v : Config} (hw : Displays u c w)
    (hc : v ∈ TM2.step tr c) (h : Step u q P w z) : Registers.step u q w z ∧ z.x = w.x := by
  obtain ⟨l,t,r⟩ := c
  obtain ⟨hl,a,b,ha,hb⟩ := hw
  match l with
  | none => contradiction
  | some i =>
    have hi := Finset.some_mem_insertNone.mp hl
    have he : tagged u (configCode ⟨some i,t,r⟩) = some (some ⟨i,hi⟩,t) := by
      simp [tagged,configCode,restrictLabel,hi]
    rw [he] at ha
    rcases h with h|⟨_,_,_,ht,_⟩
    · refine ⟨h,?_⟩
      obtain ⟨r,k,ht,_,_,hx,_⟩ := h
      have := (stamp_eq.mp (ha.symm.trans ht)).1
      rcases r with _|_|r <;> first | contradiction | exact hx
    have := (stamp_eq.mp (ha.symm.trans ht)).1
    simp [done] at this

def At (u : Prog) (n : ℕ) (w : Work) := Displays u (init u [n]) w

theorem at_iff {n : ℕ} :
    At u n w ↔ ∃ a t, w.tag = stamp (ready u) a ∧ w.data = pack (memory n) t := by
  have hi : trNormal u .halt ∈ support u := (initial u).property
  simp only [At,Displays,init,Finset.some_mem_insertNone,hi,true_and,ready,initial,tagged,
    configCode,restrictLabel,Option.bind_some,dite_eq_left,memory]

theorem done_iff {n : ℕ} :
    Displays u (halt [result n]) w ↔
      ∃ a t, w.tag = stamp (done u) a ∧ w.data = write (issueCmd n).1 (pack (memory (issueCmd n).2) t) := by
  simp only [Displays,halt,Finset.none_mem_insertNone,true_and,done,tagged,
    configCode,restrictLabel,Option.bind_none,← encoded]
  rfl

variable {n : ℕ}

theorem restart_exists {x : I} (hw : Displays u (halt [result n]) w)
    (h : Acts s (issueCmd n).1 w.x x) (q : ℝ) :
    ∃ z, Step u q (Guard s) w z ∧ At u (issueCmd n).2 z ∧ z.x = x := by
  obtain ⟨a,t,ht,hd⟩ := done_iff.mp hw
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨resumed u (issueCmd n).1 f a,x,pack (memory (issueCmd n).2) t⟩,
    .inr ⟨(issueCmd n).1,f,a,ht,rfl,hd,hf⟩,at_iff.mpr ⟨_,_,rfl,rfl⟩,rfl⟩

theorem restart_only (hw : Displays u (halt [result n]) w) (h : Step u q (Guard s) w z) :
    Acts s (issueCmd n).1 w.x z.x ∧ At u (issueCmd n).2 z := by
  rcases h with h|⟨c,f,r,_,hz,hd,g⟩
  · obtain ⟨_,e,_⟩ := hw.next h
    contradiction
  obtain ⟨a,t,_,hd'⟩ := done_iff.mp hw
  obtain ⟨rfl,he⟩ := write_inj (hd.symm.trans hd')
  exact ⟨⟨f,g⟩,at_iff.mpr ⟨_,_,hz,he⟩⟩

end SwitchingUES.Supplement.Scanner
