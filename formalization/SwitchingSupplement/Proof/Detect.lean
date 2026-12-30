module

public import SwitchingSupplement.Proof.Flags

/-! Two real observability tests suffice for both parts of separation, including complex moments. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical

variable {I : Type} {m n r : ℕ} {v : Law} {t : ℝ}

def blind (h : I) (σ : I → ℚ) (b : Bool) (T : Tensor (m+1) I) : Prop :=
  if b then (∀ w, (flipSign σ w:ℝ) * T w = T w) ∧ T (fun _ => h) = 0
  else ∀ w : Tuple m I, T (Fin.cons h w) = 0

def blindC (h : I) (σ : I → ℚ) (b : Bool) (T : Tuple (m+1) I → ℂ) : Prop :=
  if b then (∀ w, parity (complexSigns σ) w * T w = T w) ∧ T (fun _ => h) = 0
  else ∀ w : Tuple m I, T (Fin.cons h w) = 0

theorem blind_parts {h : I} {σ : I → ℚ} {b : Bool} {T : Tuple (m+1) I → ℂ}
    (a : blindC h σ b T) : blind h σ b (reVec T) ∧ blind h σ b (imVec T) := by
  cases b
  · simp only [blindC,Bool.false_eq_true,ite_false] at a
    simp [blind,reVec,imVec,a]
  simp only [blindC,ite_true] at a
  have e (w) : (flipSign σ w : ℂ) * T w = T w := by
    simpa [flipSign,parity,complexSigns] using a.1 w
  simp only [blind,ite_true,reVec,imVec,a.2,Complex.zero_re,Complex.zero_im,and_true]
  constructor <;> intro w
  · simpa using congrArg Complex.re (e w)
  · simpa using congrArg Complex.im (e w)

def separates [Fintype I] (A : FieldOp I) (h : I) (σ : I → ℚ)
    (W : TestRows I (m+1) r) (b : Bool) :=
  ∀ v, Control v → ∀ y, Motion (tensor A (m+1)) v y →
    (∀ t : ℝ, 0 ≤ t → zeroes W (y t) ∧ blind h σ b (y t)) → y 0 = 0

variable [Fintype I] {L : Moment I} {A : FieldOp I}

def trace (A : FieldOp I) (v : Law) (m : ℕ) (L : Moment I) (t : ℝ) (w : Tuple m I) :=
  L (change (Pencil.evolve A v t) (word w))

theorem trace_test {W : TestRows I m r} (a : Kills (ideal W (Pencil.evolve A v)) L)
    (ht : 0 ≤ t) : zeroC W (trace A v m L t) := by
  intro i
  have e := a _ (Ideal.subset_span
    (show change (Pencil.evolve A v t) (rowPoly (W i)) ∈ {f | ∃ t : ℝ, 0 ≤ t ∧
        ∃ q ∈ range (rowPoly ∘ W), f = change (Pencil.evolve A v t) q} from
      ⟨t,ht,_,⟨i,rfl⟩,rfl⟩))
  simpa only [cAct,rowPoly,map_sum,map_smul,smul_eq_mul,trace] using e

variable [Nonempty I]

theorem trace_duo (ha : Pencil A) (hv : Control v) :
    Duo (tensor A m) v (trace A v m L) := by
  have d t w : trace A v m L t w =
      ∑ z : Tuple m I, ((∏ i, Pencil.evolve A v t (w i) (z i) : ℝ):ℂ) * L (word z) := by
    simp only [trace,change_word,Complex.ofReal_prod]
  constructor
  · convert expand_motion ha hv (fun z : Tuple m I => (L (word z)).re) using 1
    funext t w
    simp [reVec,d,expand,-Complex.ofReal_prod]
  · convert expand_motion ha hv (fun z : Tuple m I => (L (word z)).im) using 1
    funext t w
    simp [imVec,d,expand,-Complex.ofReal_prod]

theorem trace_zero {h : I} {σ : I → ℚ} {W : TestRows I (m+1) r} {b : Bool}
    (ha : Pencil A) (hv : Control v) (s : separates A h σ W b)
    (g : Grade (m+1) L) (k : Kills (ideal W (Pencil.evolve A v)) L)
    (e : ∀ t, 0 ≤ t → blindC h σ b (trace A v (m+1) L t)) : L = 0 := by
  let f := trace A v (m+1) L
  have a : Duo (tensor A (m+1)) v f := trace_duo ha hv
  have i t ht := (zero_parts _ _).mp (trace_test k (t := t) ht)
  have b₁ := s _ hv _ a.real (fun t ht => ⟨(i t ht).1,(blind_parts (e t ht)).1⟩)
  have b₂ := s _ hv _ a.imag (fun t ht => ⟨(i t ht).2,(blind_parts (e t ht)).2⟩)
  apply g.zero
  intro w
  have u : f 0 w = 0 := Complex.ext (congrFun b₁ w) (congrFun b₂ w)
  have id : change (1 : Matrix I I ℝ) = AlgHom.id ℂ _ := by
    ext i; simp [change_X,Matrix.one_apply,apply_ite,ite_mul]
  simpa [f,trace,ha.start hv,id] using u

theorem good {U : Bank n} {W : TestRows (GridIx n) (m+1) r}
    (s : ∀ b, separates U.grid base signs W b) (hv : Control v) :
    Good (ideal W (Pencil.evolve U.grid v)) base (complexSigns signs) (m+1) := by
  constructor
  · intro L g k e
    apply trace_zero U.grid_aff hv (s false) g k
    intro t ht
    simp only [blindC,Bool.false_eq_true,ite_false]
    intro w
    rw [trace,word_cons,map_mul,change_base U hv ht,← slice_apply,e]
    rfl
  intro L g k a e
  apply trace_zero U.grid_aff hv (s true) g k
  intro t ht
  simp only [blindC,ite_true]
  refine ⟨fun w => parity_move U hv ht w a,?_⟩
  rw [trace,const_word,map_pow,change_base U hv ht,e]

end SwitchingUES.Supplement.Lift
