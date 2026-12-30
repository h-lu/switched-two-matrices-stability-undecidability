module

public import SwitchingUES.Proof.Traces

/-! The real registers of the comparison and simulation program. Control lives above the history on a single stack. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


/-- Tags below the scan phase always give the bounded program label and local store. -/
abbrev Ctrl (u : Prog) := Option (Option (Label u) × Store)

def restrictLabel (u : Prog) (l : Option Λ') : Option (Label u) :=
  l.bind fun a => if h : a ∈ support u then some ⟨a,h⟩ else none

def tagged (u : Prog) (c : StateCode) : Ctrl u := some (restrictLabel u c.1,c.2)

abbrev Simulation (u : Prog) := Σ q : Label u × Store, ↥(traces (tr q.1.val) q.2)

/-- None and some none represent the two weak guards. -/
abbrev Rule (u : Prog) := Option (Option (Simulation u))

variable {u : Prog}

def source : Rule u → Ctrl u
  | some (some b) => some (some b.1.1,b.1.2)
  | _ => none

def dest : Rule u → Ctrl u
  | none => none
  | some none => some (some (initial u),none)
  | some (some b) => tagged u b.2.val.out

def operations : Rule u → List Op
  | none => [.push .main .bit0]
  | some none => []
  | some (some b) => b.2.val.ops

def halve (v : I) : I := ⟨v.val/2, by constructor <;> linarith [v.property.1,v.property.2]⟩

def prepare (v : I) : I := ⟨(7 + v.val)/8, by constructor <;> linarith [v.property.1,v.property.2]⟩

theorem halve_inj : Function.Injective halve := by
  intro x y h
  have h' : x.val / 2 = y.val / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

theorem prepare_inj : Function.Injective prepare := by
  intro x y h
  have h' : (7 + x.val) / 8 = (7 + y.val) / 8 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

def enabled (s : ℝ) : Rule u → I → Prop
  | none, v => s ≤ (halve v).val
  | some none, v => (halve v).val ≤ s
  | some (some _), _ => True

def changeX : Rule u → I → I
  | none => halve
  | some _ => id

theorem change_inj (r : Rule u) : Function.Injective (changeX r) := by
  cases r
  · exact halve_inj
  · exact Function.injective_id

structure Work where
  tag : I
  x : I
  data : Data

def inputTape (e : ℕ) : Tape := K'.elim (trList [2^e]) [] [] []

def start (u : Prog) (w : Work) : Work :=
  ⟨stamp (none : Ctrl u) w.tag, prepare w.x, pack (inputTape 0) w.data⟩

def step (u : Prog) (s : ℝ) (w z : Work) : Prop :=
  ∃ (r : Rule u) (h : I), w.tag = stamp (source r) h ∧
    z.tag = stamp (dest r) (stamp r h) ∧ enabled s r w.x ∧
    z.x = changeX r w.x ∧ Exec (operations r) w.data z.data

theorem start_inj (u : Prog) : Function.Injective (start u) := by
  rintro ⟨c,x,t⟩ ⟨b,y,d⟩ e
  have h := Work.mk.inj e
  obtain rfl := stamp_inj _ h.1
  obtain rfl := prepare_inj h.2.1
  obtain rfl := pack_inj _ h.2.2
  rfl

theorem step_undo {s : ℝ} {w y z : Work} (hw : step u s w z) (hy : step u s y z) : w = y := by
  obtain ⟨r,a,hr,ha,_,hx,ht⟩ := hw
  obtain ⟨q,b,hq,hb,_,hy,hd⟩ := hy
  obtain ⟨rfl,rfl⟩ := stamp_eq.mp (stamp_eq.mp (ha.symm.trans hb)).2
  have et := hr.trans hq.symm
  have ex := change_inj _ (hx.symm.trans hy)
  have ed := Exec.undo ht hd
  cases w; cases y
  exact Work.mk.injEq .. |>.mpr ⟨et,ex,ed⟩

def machine (u : Prog) (s : ℝ) : Machine Work :=
  ⟨start u, step u s, start_inj u, step_undo⟩

def blank : Work := ⟨bottom, bottom, fun _ => bottom⟩

end SwitchingUES.Registers
