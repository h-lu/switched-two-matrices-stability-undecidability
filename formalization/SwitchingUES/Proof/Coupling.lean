module

public import SwitchingUES.Proof.Scalar

/-! The auxiliary equations of §9.2, in the order T_X, P_X, z_X and T_Y, T̂_Y, P_Y, z_Y, R. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Scalar
open scoped Classical

abbrev X (I J : Type) := I ⊕ J ⊕ Unit
abbrev Y (I J : Type) := I ⊕ I ⊕ J ⊕ Unit ⊕ Bool
abbrev Space (I J : Type) := X I J ⊕ Y I J

def tx (i : I) : Space I J := .inl (.inl i)
def px (j : J) : Space I J := .inl (.inr (.inl j))
def zx : Space I J := .inl (.inr (.inr ()))
def ty (i : I) : Space I J := .inr (.inl i)
def th (i : I) : Space I J := .inr (.inr (.inl i))
def py (j : J) : Space I J := .inr (.inr (.inr (.inl j)))
def zy : Space I J := .inr (.inr (.inr (.inr (.inl ()))))
def rr (b : Bool) : Space I J := .inr (.inr (.inr (.inr (.inr b))))

variable (S : Scalar I J D)

def drift (v : ℝ) (x : Vec (Space I J)) : Vec (Space I J) :=
  Sum.elim
    (Sum.elim (S.K v (x ∘ tx)) (Sum.elim
      (S.U.drive v (x ∘ px) (x zx))
      (fun _ => -(v * S.U.obs (x ∘ px)) + v * x (rr false))))
    (Sum.elim (S.K v (x ∘ ty)) (Sum.elim (S.K v (x ∘ th))
      (Sum.elim (S.U.drive v (x ∘ py) (x zy)) (Sum.elim
        (fun _ => -(v * S.U.obs (x ∘ py)) + v * x (rr false))
        (fun b => S.U.rot (x ∘ rr) b - if b then 0 else v * x zy)))))

theorem pencil : Pencil S.drift := by
  rintro ((i|j|_)|i|i|j|_|b)
  · exact (S.aff i).restrict tx
  · exact S.U.aff_drive px zx j
  · exact (S.U.aff_obs px).neg.add (.slope (.get (rr false)))
  · exact (S.aff i).restrict ty
  · exact (S.aff i).restrict th
  · exact S.U.aff_drive py zy j
  · exact (S.U.aff_obs py).neg.add (.slope (.get (rr false)))
  · cases b
    · exact (Aff.const ((S.U.ratRot false).restrict rr)).sub (.slope (.get zy))
    · exact (Aff.const ((S.U.ratRot true).restrict rr)).sub (.const .zero)

def free : Scheme (Space I J) where
  Y := Sum.elim (fun _ => false) (fun _ => true)
  row := rr false
  col := zx
  rowY := rfl
  colX := rfl
  A := S.drift
  aff := S.pencil
  vacancy := by
    intro v
    change -(S.U.L * pin (zx (I := I) (J := J)) (rr true)) - v * pin (zx (I := I) (J := J)) zy = 0
    simp [pin,rr,zx,zy]

variable (s v : ℝ) (x : Vec (Space I J))

theorem act_tx (i : I) : S.free.act s v x (tx i) = S.K v (x ∘ tx) i := by
  simp [Scheme.act,free,tx,drift,rr]

theorem act_ty (i : I) : S.free.act s v x (ty i) = S.K v (x ∘ ty) i := by
  simp [Scheme.act,free,ty,drift,rr]

theorem act_th (i : I) : S.free.act s v x (th i) = S.K v (x ∘ th) i := by
  simp [Scheme.act,free,th,drift,rr]

theorem act_px (j : J) :
    S.free.act s v x (px j) = S.U.drive v (x ∘ px) (x zx) j := by
  simp [Scheme.act,free,px,drift,rr]

theorem act_py (j : J) :
    S.free.act s v x (py j) = S.U.drive v (x ∘ py) (x zy) j := by
  simp [Scheme.act,free,py,drift,rr]

theorem act_zx :
    S.free.act s v x zx = -(v * S.U.obs (x ∘ px)) + v * x (rr false) := by
  simp [Scheme.act,free,zx,drift,rr]

theorem act_zy :
    S.free.act s v x zy = -(v * S.U.obs (x ∘ py)) + v * x (rr false) := by
  simp [Scheme.act,free,zy,drift,rr]

theorem act_rf :
    S.free.act s v x (rr false) = S.U.rot (x ∘ rr) false - v * x zy - (1+s) * v * x zx := by
  simp [Scheme.act,free,drift,rr]

theorem act_rt :
    S.free.act s v x (rr true) = S.U.rot (x ∘ rr) true := by
  simp [Scheme.act,free,drift,rr]

end Scalar
end SwitchingUES.Pencils
