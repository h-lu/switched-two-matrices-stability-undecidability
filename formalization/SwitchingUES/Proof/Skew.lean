module

public import SwitchingUES.Proof.Coupling

/-! Weighted skew-adjointness of the entire free array, including the two sides of the unique cross-group coupling. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES.Pencils

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]

namespace Scalar
variable (S : Scalar I J D)

private theorem split_energy (f : Space I J → ℝ) :
    ∑ i, f i =
      (∑ i, f (tx i)) + ((∑ j, f (px j)) + f zx) +
        ((∑ i, f (ty i)) + ((∑ i, f (th i)) +
          ((∑ j, f (py j)) + (f zy + (f (rr true) + f (rr false)))))) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool]
  rfl

private theorem k_zero (v c : ℝ) (x : Vec (Space I J)) (e : I → Space I J) :
    ∑ i, c * x (e i) * S.K v (x ∘ e) i = 0 := by
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (S.skew _ _)

private theorem p_sum (v z c : ℝ) (x : Vec (Space I J)) (e : J → Space I J) :
    ∑ j, c * x (e j) * S.U.drive v (x ∘ e) z j = c * (v*z*S.U.obs (x ∘ e)) := by
  simp only [mul_assoc,← Finset.mul_sum]
  rw [← mul_assoc v z]
  exact congrArg (c * ·) (S.U.balance (x ∘ e) z v)

theorem balance (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (v : ℝ) (x : Vec (Space I J)) :
    ∑ i, wt (S.free.Y i) s * x i * S.free.act s v x i = 0 := by
  rw [split_energy]
  simp only [act_tx,act_ty,act_th,act_px,act_py,act_zx,act_zy,act_rt,act_rf]
  have ax (i) : wt (S.free.Y (tx i)) s = 1 := rfl
  have bx (j) : wt (S.free.Y (px j)) s = 1 := rfl
  have cx : wt (S.free.Y zx) s = 1 := rfl
  have ay (i) : wt (S.free.Y (ty i)) s = (1+s)⁻¹ := rfl
  have ah (i) : wt (S.free.Y (th i)) s = (1+s)⁻¹ := rfl
  have by' (j) : wt (S.free.Y (py j)) s = (1+s)⁻¹ := rfl
  have cy : wt (S.free.Y zy) s = (1+s)⁻¹ := rfl
  have cr (i) : wt (S.free.Y (rr i)) s = (1+s)⁻¹ := rfl
  simp only [ax,bx,cx,ay,ah,by',cy,cr]
  rw [S.k_zero v 1 x tx,S.k_zero v _ x ty,S.k_zero v _ x th,
    S.p_sum v _ 1 x px,S.p_sum v _ _ x py]
  simp only [Chain.rot, Bool.false_eq_true,ite_false,ite_true,Function.comp_apply]
  have hp : 1+s ≠ 0 := by linarith [hs.1]
  field_simp
  ring

end Scalar
end SwitchingUES.Pencils
