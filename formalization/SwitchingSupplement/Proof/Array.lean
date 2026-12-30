module

public import SwitchingSupplement.Proof.Blocks

/-! Effective real and rational arrays with varying index sets. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Uniform


variable {X Y : Type} [Context X] [Context Y] {I J : X → Type} [∀ x, Named (I x)]
  [∀ x, Named (J x)] {A : Type} [Primcodable A] {n : X → ℕ} {r : Y → X}

def AV (v : (x : X) → I x → ℝ) := Al fun z : Sigma I => v z.1 z.2
def RV (v : (x : X) → I x → A) := C fun z : Sigma I => v z.1 z.2
variable {v : (x : X) → I x → ℝ} {u : (x : X) → I x → A}

theorem AV.get (h : AV v) (hr : Over r) {i : (y : Y) → I (r y)} (hi : M i) :
    Al fun y => v (r y) (i y) := Al.via h (hr.extend hi)

theorem RV.get (h : RV u) (hr : Over r) {i : (y : Y) → I (r y)} (hi : M i) :
    C fun y => u (r y) (i y) := C.restrict h (hr.extend hi)

theorem AV.use (h : AV v) {i : ∀ x, I x} (hi : M i) :
    Al fun x => v x (i x) := h.get Over.id hi

theorem RV.use (h : RV u) {i : ∀ x, I x} (hi : M i) :
    C fun x => u x (i x) := h.get Over.id hi

theorem AV.via (h : AV v) (hr : Over r) : AV fun y => v (r y) :=
  h.get (hr.comp base) index

theorem RV.via (h : RV u) (hr : Over r) : RV fun y => u (r y) :=
  h.get (hr.comp base) index

theorem AV.eq {w : ∀ x, I x → ℝ} (h : AV v) (g : AV w) (l : Listed I) :
    Test fun x => v x = w x :=
  (l.every (p := fun x i => v x i = w x i) (Al.eq h g)).congr fun _ => funext_iff.symm

theorem AV.read : AV (fun z : Block I => z.val) := Uniform.read

theorem C.over {d : X → ℕ} (h : C d) : Over d := ⟨h,fun _ _ _ => trivial⟩

end SwitchingUES.Supplement.Uniform
