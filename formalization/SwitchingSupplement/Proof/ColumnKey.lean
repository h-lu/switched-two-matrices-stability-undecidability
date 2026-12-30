module

public import SwitchingSupplement.Proof.ColumnLift

/-! Scaling the distinguished column of the output rows. At zero scaling only the detached coordinate can survive. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Column


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

variable {S : Detector p I J O} {ξ : ℚ} {s ρ : Point p}
  {v : Law} {x : ℝ → Vec (Space p I J)} {T : ℝ → Vec I} {t : ℝ}

def key (S : Detector p I J O) : Space p I J := tx S.key

def warp (S : Detector p I J O) (ξ : ℚ) (w : Vec (Space p I J)) (i : Space p I J) :=
  if i = key S then (ξ:ℝ) * w i else w i

theorem rat_warp (S : Detector p I J O) (ξ : ℚ) (i : Space p I J) :
    Form (fun w => warp S ξ w i) := by
  by_cases h : i = key S
  · simp only [warp,h,ite_true]; exact Form.mul _ (.get _)
  simp only [warp,h,ite_false]; exact .get _

theorem inverse {w : Vec (Space p I J)} (h : ξ ≠ 0) :
    warp S ξ (warp S ξ⁻¹ w) = w := by
  ext i
  by_cases b : i = key S <;> simp [warp,b,h]

theorem warp_zero (w : Vec (Space p I J)) (a : w (key S) = 0) :
    warp S 0 w = w := by
  ext i
  by_cases b : i = key S <;> simp [warp,b,a]

theorem warp_tx (S : Detector p I J O) (ξ : ℚ) (w : Vec (Space p I J)) (r : ℝ) :
    S.K r (warp S ξ w ∘ tx) = S.K r (w ∘ tx) := by
  apply S.insensitive
  intro i h
  simp [warp,tx,key,h]

theorem move_key (r : ℝ) (w : Vec (Space p I J)) : move S ξ s r w (key S) = 0 :=
  S.constant _ _

theorem move_warp (r : ℝ) (w : Vec (Space p I J)) (c : ℚ) :
    move S ξ s r (warp S c w) = move S ξ s r w := by
  have e : warp S c w ∘ px = w ∘ px := by ext; simp [warp,px,tx,key]
  have f (l) : warp S c w ∘ block l = w ∘ block l := by ext; simp [warp,tx,key,block]
  have g : warp S c w zx = w zx := by simp [warp,tx,key,zx]
  have q (l) : warp S c w ∘ ty l = w ∘ ty l := congrArg (· ∘ Sum.inl) (f l)
  have u (l) : warp S c w ∘ th l = w ∘ th l :=
    congrArg (· ∘ (Sum.inr ∘ Sum.inl)) (f l)
  have m (l) : warp S c w ∘ py l = w ∘ py l :=
    congrArg (· ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inl)) (f l)
  have d (l) : warp S c w (zy l) = w (zy l) := congrFun (f l) (.inr (.inr (.inr (.inl ()))))
  have a (l) : warp S c w ∘ rr l = w ∘ rr l :=
    congrArg (· ∘ (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) (f l)
  have b (l) : warp S c w (rr l false) = w (rr l false) := congrFun (a l) _
  simp only [move,warp_tx,e,g,q,u,m,d,a,b]

theorem rescale (h : Motion (move S ξ s) v x) (c : ℚ) :
    Motion (move S ξ s) v (fun t => warp S c (x t)) := by
  constructor
  · intro i; exact (rat_warp S c i).ac h.ac
  filter_upwards [h.der] with t ht
  rw [move_warp]
  intro i
  by_cases b : i = key S
  · subst i
    simpa only [warp,ite_true,move_key,mul_zero] using (ht (key S)).const_mul (c:ℝ)
  simp only [warp,b,ite_false]; exact ht i

def body (S : Detector p I J O) (ξ : ℚ) (s : Point p) : Body (Space p I J) (Out p J O) :=
  ⟨move S ξ s,fun _ d w => check S ξ d (warp S ξ w)⟩

theorem solution (h : (body S ξ s).silent v x) (e : warp S ξ (x 0) ≠ 0) :
    Solution S ξ s v (fun t => warp S ξ (x t)) := by
  have g := rescale h.1 ξ
  refine ⟨g,fun t ht => (rows S ξ _).mp ?_,e⟩
  intro d
  exact Body.vanish g.ac (rational S ξ d) (h.2.mono fun _ ha => ha d) t ht

theorem detached {K : Set (Point p)} (he : S.Exact K) (hv : Control v)
    (h : (body S 0 s).silent v x) (z : x 0 (key S) = 0) : x 0 = 0 := by
  by_contra ne
  have a := (solution h (by rwa [warp_zero _ z])).matching he hv
  apply a.2.1
  rw [warp_zero _ z]
  exact z

theorem partial_lift {U : Set ℝ} (h : S.Track v T s U) (a : ξ ≠ 0) :
    (body S ξ s).Partial v (fun t => warp S ξ⁻¹ (assemble S ξ s (T t))) U := by
  refine ⟨rescale (assemble_motion h ξ) _,?_,fun t ht d => ?_⟩
  · intro e
    apply assemble_ne (S := S) (ξ := ξ) (s := s) h.ne
    rw [← inverse (S := S) (w := assemble S ξ s (T 0)) a,e]
    ext i; simp [warp]
  change check S ξ d (warp S ξ _) = 0
  rw [inverse a]
  exact (rows S _ _).mpr (assemble_rows h ξ ht) d

theorem circuit {K : Set (Point p)} (he : S.Exact K) (a : ξ ≠ 0) :
    (body S ξ s).Circuit (s ∈ K) := by
  constructor
  · rintro v hv ⟨x,h,hx⟩
    have e : warp S ξ (x 0) ≠ 0 := by
      intro e
      apply hx
      have b := inverse (S := S) (w := x 0) (inv_ne_zero a)
      rw [inv_inv,e] at b
      rw [← b]
      ext i; simp [warp]
    have g := (solution h e).matching he hv
    exact ⟨g.1,g.2.2 a⟩
  intro hs
  obtain ⟨v,hv,y,hy⟩ := he.realize _ hs
  exact ⟨_,hv,(partial_lift hy a).works⟩

end SwitchingUES.Supplement.Column
