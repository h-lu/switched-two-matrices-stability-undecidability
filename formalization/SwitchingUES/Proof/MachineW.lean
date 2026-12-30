module

public import SwitchingUES.Proof.Wires

/-! Encoding the real guarded program by rational equalities with bounded witnesses. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)

variable {X J A : Type} {V : X → J → ℝ} {f g : X → I}

variable {u : Prog} {z y : X → Data} {w v : X → Work}

theorem Op.gate (a : Op) (h : ArrayW V z) (k : ArrayW V y) :
    Gate V (fun x => a.act (z x) (y x)) := by
  cases a with
  | push i b => exact k.eq (h.update i ((h i).stampW (some b)))
  | read i p b =>
    simp only [Op.act]
    apply Gate.bind single
    apply Gate.and
    · exact ((h i).fst single).eq (Wire.bound.stampW b)
    · by_cases hp : (p && b.isSome) = true
      · simp only [hp,ite_true]
        exact (k.fst single).eq ((h.fst single).update i Wire.bound)
      · simp only [hp]
        exact (k.fst single).eq (h.fst single)

theorem Exec.gate (l : List Op) (h : ArrayW V z) (k : ArrayW V y) :
    Gate V (fun x => Exec l (z x) (y x)) := by
  induction l generalizing X J with
  | nil => exact k.eq h
  | cons a l ih =>
    simp only [Exec]
    apply Gate.bind (cube K')
    exact (a.gate (h.fst _) ArrayW.bound).and (ih ArrayW.bound (k.fst _))

structure WorkW (V : X → J → ℝ) (w : X → Work) : Prop where
  tag : Wire V (fun x => (w x).tag)
  reg : Wire V (fun x => (w x).x)
  data : ArrayW V (fun x => (w x).data)

def workBox : Box Work where
  idx := Unit ⊕ Unit ⊕ K'
  fin := inferInstance
  get := fun w => Sum.elim (fun _ => w.tag) (Sum.elim (fun _ => w.x) w.data)
  onto := by
    intro f
    refine ⟨⟨f (.inl ()),f (.inr (.inl ())),fun k => f (.inr (.inr k))⟩,?_⟩
    funext i
    rcases i with ⟨⟩ | ⟨⟩ | i <;> rfl

namespace WorkW

theorem fst (h : WorkW V w) (C : Box A) : WorkW (extend V C) (fun p => w p.1) :=
  ⟨h.tag.fst C,h.reg.fst C,h.data.fst C⟩

theorem bound : WorkW (extend V workBox) Prod.snd :=
  ⟨Wire.snd workBox (.inl ()),Wire.snd workBox (.inr (.inl ())),
    fun i => Wire.snd workBox (.inr (.inr i))⟩

theorem init (h : WorkW V w) (u : Prog) : WorkW V (fun x => start u (w x)) :=
  ⟨h.tag.stampW (none : Ctrl u),h.reg.prepareW,fun i => (h.data i).wordW (inputTape 0 i)⟩

theorem stepW (u : Prog) (hs : Wire V f) (h : WorkW V w) (k : WorkW V v) :
    Gate V (fun x => step u (f x).val (w x) (v x)) := by
  unfold step
  apply Gate.finite
  intro r
  apply Gate.bind single
  apply Gate.and
  · exact (h.tag.fst single).eq (Wire.bound.stampW (source r))
  apply Gate.and
  · exact (k.tag.fst single).eq ((Wire.bound.stampW r).stampW (dest r))
  apply Gate.and
  · match r with
    | none => exact (hs.le h.reg.halveW).fst _
    | some none => exact (h.reg.halveW.le hs).fst _
    | some (some _) => exact Gate.constant _ _
  apply Gate.and
  · cases r with
    | none => exact (k.reg.eq h.reg.halveW).fst _
    | some _ => exact (k.reg.eq h.reg).fst _
  · exact (Exec.gate _ h.data k.data).fst _

end WorkW
end SwitchingUES.Registers
