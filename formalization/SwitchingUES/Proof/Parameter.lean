module

public import SwitchingUES.Proof.Make

/-! The parameter ports are a square and the product of that same minor with a Cramer numerator. Their proportionality holds at every singular minor as well. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Tensors MvPolynomial Pencils
variable {n k : ℕ}

abbrev Selector (n k : ℕ) := Slot k → Ax n

def project (b : Bool) : GridIx n := (none,some b)

theorem rename_at (f : Ang) (x : Ax n → ℂ) (z p) :
    aeval (showAt x z p) (rename project f) = aeval p f := by
  rw [aeval_rename,show showAt x z p ∘ project = p from funext (show_p x z p)]

theorem cast_eval {I : Type} (x : Vec I) (f : QPoly I) :
    ((aeval x f:ℝ):ℂ) = aeval (cx x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g h k => rw [map_add,map_add,Complex.ofReal_add,h,k]
  | mul_X f i h => rw [map_mul,map_mul,Complex.ofReal_mul,h,aeval_X,aeval_X]; rfl

theorem map_minor {I J K : Type} [Fintype J] [DecidableEq J] (u : K → ℂ)
    (r : J → I) (M : Matrix I J (QPoly K)) :
    aeval u (minor r M) = minor r (M.map (aeval u)) := by
  exact RingHom.map_det ((aeval u).toRingHom) (pick r M)

theorem map_num {I J K : Type} [Fintype J] [DecidableEq J] (u : K → ℂ)
    (r : J → I) (M : Matrix I J (QPoly K)) (y : I → QPoly K) (i : J) :
    aeval u (nums r M y i) = nums r (M.map (aeval u)) (aeval u ∘ y) i := by
  rw [nums,Matrix.cramer_apply,nums,Matrix.cramer_apply]
  refine (RingHom.map_det (aeval u).toRingHom ((pick r M).updateCol i (y ∘ r))).trans ?_
  congr 1
  ext a b
  by_cases e : b = i <;> simp [pick,e]

namespace Setup
variable (B : Setup n k) (r : Selector n k) (E : EdgeSystem k)

def symM : Matrix (Ax n) (Slot k) (QPoly (GridIx n)) :=
  Matrix.of fun i j => rename project (B.U.statePoly (B.S.columnPoly n j) i)

def symY (i : Ax n) : QPoly (GridIx n) :=
  X (cell i, none) - rename project (B.U.statePoly (B.S.guidePoly n) i)

def mark := minor r B.symM
def numerator := nums r B.symM B.symY (some (false,E.rho))

theorem symM_eq (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    B.symM.map (aeval (showAt x z p)) = B.M p := by
  ext i j
  rw [Matrix.map_apply,symM,Matrix.of_apply,rename_at]; rfl

theorem symY_eq (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    aeval (showAt x z p) ∘ B.symY = x - B.G p := by
  funext i
  rw [Function.comp_apply,symY,map_sub,aeval_X,show_x,rename_at]; rfl

theorem mark_eq (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    aeval (showAt x z p) (B.mark r) = minor r (B.M p) := by
  rw [mark,map_minor,B.symM_eq]

theorem num_eq (a : Data k) (z : ℂ) (p : Phase) :
    aeval (showAt (B.position p (cx a)) z p) (B.numerator r E) =
      minor r (B.M p) * (group a false E.rho:ℂ) := by
  rw [numerator,map_num,B.symM_eq,B.symY_eq,position,add_sub_cancel_left,nums_eq]
  rfl

def detects := minor r (B.M (angle (Real.pi/2))) ≠ 0

theorem select : ∃ r, B.detects r :=
  full_rows (B.injective _ (Phase.circle_angle _) (by simp))

theorem prop {u : Vec (GridIx n)} {p : Phase} {s : ℝ} {z : ℂ} {a : Data k}
    (hu : cx u = showAt (B.position p (cx a)) z p) (hs : group a false E.rho = s) :
    aeval u (B.mark r * B.numerator r E) = s * aeval u (B.mark r ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,cast_eval,cast_eval,hu,map_mul,map_pow,B.num_eq,B.mark_eq,hs]
  ring

end Setup
end SwitchingUES.Waves
