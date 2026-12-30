module

public import SwitchingUES.Proof.MachineW

/-! A fixed rational coding of the finite control and all real registers. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)

variable {X J A : Type} {V : X → J → ℝ} {f g : X → I}

abbrev Key := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ workBox.idx
abbrev Marked := Node I Work
abbrev CodeVec := Key → I

open Node

set_option backward.isDefEq.respectTransparency false in
inductive Place
| e | l | p | d | q | x
deriving Fintype, DecidableEq

def make : Place → I → I → I → Work → Marked
  | .e => E
  | .l => L
  | .p => P
  | .d => D
  | .q => Q
  | .x => Node.X

def unpack : Marked → Place × I × I × I × Work
  | .E a b r w => (.e,a,b,r,w)
  | .L a b r w => (.l,a,b,r,w)
  | .P a b r w => (.p,a,b,r,w)
  | .D a b r w => (.d,a,b,r,w)
  | .Q a b r w => (.q,a,b,r,w)
  | .X a b r w => (.x,a,b,r,w)

theorem unpack_inj : Function.Injective unpack := by
  let g (p : Place × I × I × I × Work) := make p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  exact (show Function.LeftInverse g unpack from fun n => by cases n <;> rfl).injective

def nodeCode (n : Marked) : CodeVec :=
  let (s,a,b,r,w) := unpack n
  Sum.elim (fun _ => stamp s bottom) (Sum.elim (fun _ => a)
    (Sum.elim (fun _ => b) (Sum.elim (fun _ => r) (workBox.get w))))

theorem node_inj : Function.Injective nodeCode := by
  intro n m h
  apply unpack_inj
  unfold nodeCode at h
  generalize unpack n = u at h ⊢
  generalize unpack m = v at h ⊢
  obtain ⟨s₁,a,b,r,w⟩ := u
  obtain ⟨s₂,c,d,t,z⟩ := v
  have hp : s₁ = s₂ := (stamp_eq.mp (congrFun h (.inl ()))).1
  have ha : a = c := congrFun h (.inr (.inl ()))
  have hb : b = d := congrFun h (.inr (.inr (.inl ())))
  have hr : r = t := congrFun h (.inr (.inr (.inr (.inl ()))))
  have hw (i : workBox.idx) : workBox.get w i = workBox.get z i :=
    congrFun h (.inr (.inr (.inr (.inr i))))
  have he : w = z := by
    cases w; cases z
    exact (Work.mk.injEq ..).mpr ⟨hw (.inl ()),hw (.inr (.inl ())),
      funext fun i => hw (.inr (.inr i))⟩
  rw [hp,ha,hb,hr,he]

theorem makeW (s : Place) {a b r : X → I} {w : X → Work}
    (ha : Wire V a) (hb : Wire V b) (hr : Wire V r) (hw : WorkW V w) :
    ArrayW V (fun x => nodeCode (make s (a x) (b x) (r x) (w x))) := by
  have hu (x : X) : unpack (make s (a x) (b x) (r x) (w x)) = (s,a x,b x,r x,w x) := by
    cases s <;> rfl
  intro i
  simp only [nodeCode,hu]
  rcases i with _ | _ | _ | _ | _ | _ | i
  · exact Wire.bottomW.stampW s
  · exact ha
  · exact hb
  · exact hr
  · exact hw.tag
  · exact hw.reg
  · exact hw.data i

end SwitchingUES.Registers
