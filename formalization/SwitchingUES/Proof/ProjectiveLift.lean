module

public import SwitchingUES.Proof.Projective

/-! Realization on a rational skew pencil. Any nonzero output-free motion forces an actual projective point. A pair of real tracks spans all output-free motions. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Pencils MeasureTheory Filter

variable [Fintype I] [Fintype J]
namespace Script.Lift
variable {B : Script I J} (H : B.Lift n) {v : Law} {s : ℝ}
    {x y : ℝ → Vec I} {u w : ℝ → Tensor n I}

def scalar : Scalar (Tuple n I) J H.tests.D where
  U := B.U
  K := tensor B.A n
  aff := tensor_aff B.aff n
  skew := by
    let : Nonempty I := ⟨B.h⟩
    exact tensor_skew B.skew
  C := H.tests.C
  ratC := H.tests.rat
  P := fun w j => H.read (Port.P j) w
  Z := H.read Port.Z
  E := fun w j => H.read (Port.E j) w
  R := fun w i => H.read (Port.R i) w
  d₀ := H.read (Port.d false)
  d₁ := H.read (Port.d true)
  ratP := fun _ => H.row _
  ratZ := H.row _
  ratE := fun _ => H.row _
  ratR := fun _ => H.row _
  rat₀ := H.row _
  rat₁ := H.row _

theorem rows (h : H.scalar.Quiet v u) (t : ℝ) (ht : 0 ≤ t) :
    Constraints B.G B.σ (u t) :=
  (H.eq _).mp (h.output t ht)

theorem live (hv : Control v) (h : H.scalar.Quiet v u) :
    Live (B.ideal v) n (moment (u 0)) := by
  let : Nonempty I := ⟨B.h⟩
  exact ⟨moment_grade _,trapped B.aff hv h.motion (H.rows h)⟩

theorem point_of (hv : Control v) (h : H.scalar.Quiet v u) (hn : u 0 ≠ 0) :
    B.point v := by
  have hc := H.rows h 0 le_rfl
  exact H.recover v hv _ (moment_grade _) (H.live hv h).kill hc.even (fun e => hn (hc.1.detect e))

theorem spans (hv : Control v) (h : H.scalar.Quiet v u) (hn : u 0 ≠ 0)
    (k : H.scalar.Quiet v w) :
    ∃ c : ℝ, ∀ t, 0 ≤ t → w t = c • u t := by
  let : Nonempty I := ⟨B.h⟩
  have hu := H.rows h 0 le_rfl
  have hw := H.rows k 0 le_rfl
  obtain ⟨a,ha⟩ := (H.grade v hv).prop (H.live hv k) hw.even (H.live hv h) hu.even
    (fun e => hn (hu.1.detect e))
  have he : w 0 = a.re • u 0 := by
    funext z
    have e := DFunLike.congr_fun ha (word z)
    rw [hw.1.read,LinearMap.smul_apply,smul_eq_mul,hu.1.read] at e
    simpa using congrArg Complex.re e
  refine ⟨a.re,fun t ht => ?_⟩
  have e := H.scalar.aff.unique hv (h.scale a.re).motion ht
  exact (H.scalar.aff.unique hv k.motion ht).trans (by rw [he,← e])

theorem quiet (hv : Control v) (h : B.Track v s x y) :
    H.scalar.Quiet v (fun t => pairAvg n (x t) (y t)) := by
  have e := tensor_aff B.aff n
  exact ⟨(add_motion e (power_motion B.aff n h.left)
    (power_motion B.aff n h.right)).scale e _,fun t ht => (H.eq _).mpr
      (average_rows (h.rayX _ ht) (h.rayY _ ht) (h.flip _ ht) (H.signs v hv) _)⟩

theorem value (h : B.Track v s x y) (t : ℝ) (i : Port J) :
    H.read i (pairAvg n (x t) (y t)) = B.mean (x t) (y t) i := by
  rw [pairAvg,(H.row i).scale,(H.row i).plus,H.pure _ _ (h.hx t),H.pure _ _ (h.hy t)]
  rfl

theorem rigid (hv : Control v) (h : B.Track v s x y) :
    H.scalar.Rigid v (fun t => pairAvg n (x t) (y t)) s := by
  let T (t : ℝ) := pairAvg n (x t) (y t)
  let g (t : ℝ) := B.mean (x t) (y t)
  have hp (t) : H.scalar.P (T t) = g t ∘ Port.P := funext fun j => H.value h t (Port.P j)
  have hz (t) : H.scalar.Z (T t) = g t Port.Z := H.value h t _
  have he (t) : H.scalar.E (T t) = g t ∘ Port.E := funext fun j => H.value h t (Port.E j)
  have hr (t) : H.scalar.R (T t) = g t ∘ Port.R := funext fun j => H.value h t (Port.R j)
  have hd (t) : H.scalar.d₀ (T t) = g t (Port.d false) := H.value h t _
  have hi (t) : H.scalar.d₁ (T t) = g t (Port.d true) := H.value h t _
  have hne : T 0 ≠ 0 := by
    intro e
    have b := congrFun e (fun _ => B.h)
    norm_num [T,pairAvg,power_key _ (h.hx _),power_key _ (h.hy _)] at b
  have hq := H.quiet hv h
  have a := h.shows
  change H.scalar.Rigid v T s
  refine ⟨⟨hq,hne,?_,?_⟩,fun _ k => H.spans hv hq hne k,?_,?_,?_⟩
  · filter_upwards [a.p,a.z,a.e,a.r,a.obs] with t p z e r o
    have bp : H.scalar.P ∘ T = fun t => g t ∘ Port.P := funext hp
    have bz : H.scalar.Z ∘ T = fun t => g t Port.Z := funext hz
    have be : H.scalar.E ∘ T = fun t => g t ∘ Port.E := funext he
    have br : H.scalar.R ∘ T = fun t => g t ∘ Port.R := funext hr
    constructor
    · rw [bp,hp,hz]; exact p
    · rw [bz,hp]; exact z
    · rw [be,he]; exact e
    · rw [br,hr]; exact r
    · rw [he,hr]; exact o
  · intro t ht; rw [hd,hi]; exact a.readout _ ht
  · obtain ⟨t,ht,b⟩ := a.detect
    exact ⟨_,ht,by rw [hd]; exact b⟩
  · simp only [hz]; exact a.movingZ
  · simp only [hr]; exact a.movingR

end Script.Lift
end SwitchingUES.Tensors
