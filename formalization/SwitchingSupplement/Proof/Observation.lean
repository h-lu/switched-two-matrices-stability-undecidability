module

public import SwitchingSupplement.Proof.Evaluation

public import SwitchingSupplement.Proof.Endpoints

/-! A real skew pencil has no nonzero output-free motion iff its rational Gram damping gives UES. The test includes all measurable controls. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Dynamics


open Pencils

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} {A : Family 2 n}
  {v : Law} {B : ℝ → Mat n ℝ} {e : I ≃ Fin n} {D : FieldOp I}

def adj (F : J → Vec I → ℝ) (x : Vec I) (i : I) := ∑ j, F j (pin i) * F j x

def damp (D : FieldOp I) (F : J → Vec I → ℝ) : FieldOp I :=
  fun r x i => D r x i - adj F x i

def cost (F : J → Vec I → ℝ) (x : Vec I) := ∑ j, (F j x)^2
def free (F : J → Vec I → ℝ) (x : Vec I) := ∀ j, F j x = 0

def detects (D : FieldOp I) (F : J → Vec I → ℝ) :=
  ∀ v, Control v → ∀ x, Motion D v x → (∀ t : ℝ, 0 ≤ t → free F (x t)) → x 0 = 0

variable {F : J → Vec I → ℝ}

theorem damp_pencil (h : Pencil D) (f : ∀ j, Form (F j)) : Pencil (damp D F) := by
  classical
  intro i
  apply (h i).sub
  apply Pencils.Aff.const
  apply Form.sum
  intro j _
  obtain ⟨a,ha⟩ := f j
  have e : F j (pin i) = (a i : ℝ) := by rw [ha]; simp [pin,mul_ite]
  simp only [e]
  exact Form.mul _ (f j)

omit [Fintype I] in
theorem cost_zero {x : Vec I} : cost F x = 0 ↔ free F x := by
  simp only [cost,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.mem_univ,forall_true_left,sq_eq_zero_iff,free]

omit [Fintype I] in
theorem damp_eq {x : Vec I} (h : free F x) (s : ℝ) : damp D F s x = D s x := by
  unfold free at h
  ext i
  simp [damp,adj,h]

theorem dot (f : ∀ j, Form (F j)) (x : Vec I) :
    ∑ i, x i * adj F x i = cost F x := by
  simp only [adj,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [show (∑ i, x i * F j (pin i)) = F j x from
    (Finset.sum_congr rfl (fun i _ => mul_comm (x i) (F j (pin i)))).trans ((f j).on_basis _).symm,sq]

def one (n : ℕ) : Quad n := ⟨1,fun _ => ⟨by norm_num,le_rfl⟩⟩

theorem dissipation (sk : ∀ r x, ∑ i, x i * D r x i = 0) (f : ∀ j, Form (F j))
    (a : Represents e A (damp D F)) :
    (one n).Dissipates A (fun x => cost F (x ∘ e)) := by
  constructor
  · choose v hv using f
    simp only [cost,hv,Function.comp_apply]
    fun_prop
  · exact fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  intro j x
  have b : A j = mix A (ends j) := by fin_cases j <;> norm_num [ends,mix]
  rw [b,Quad.dot,← e.sum_comp]
  simp only [one,Pi.one_apply,one_mul]
  change (∑ i, (x ∘ e) i * (((mix A (ends j)).mulVec x ∘ e) i)) = _
  rw [a]
  simp only [damp,mul_sub,Finset.sum_sub_distrib,sk,dot f,zero_sub]

variable [NeZero n]

theorem detect_iff (sk : ∀ r x, ∑ i, x i * D r x i = 0) (f : ∀ j, Form (F j))
    (a : Represents e A (damp D F)) : detects D F ↔ UES A := by
  have d := dissipation sk f a
  rw [Quad.ues_iff_no_contact d.contractive]
  constructor
  · rintro h ⟨B,hB,he⟩
    obtain ⟨v,hv,hb,_⟩ := selector hB
    obtain ⟨x,hx,hn,hz⟩ := (d.lossless_iff hB).mp he
    have g := a.motion hb hx
    have t (r : ℝ) (hr : 0 ≤ r) : free F (x r ∘ e) := cost_zero.mp (hz r hr)
    have y : Motion D v (fun r => x r ∘ e) := by
      refine ⟨g.ac,?_⟩
      filter_upwards [g.der,ae_time.mpr (ae_of_all _ fun _ h => h)] with r hr hr'
      rw [damp_eq (t _ hr')] at hr
      exact hr
    have z := h v hv _ y t
    apply hn
    ext j; obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun z i
  intro h v hv x hx hz
  by_contra ne
  apply h
  refine ⟨_,hull A hv,(d.lossless_iff (hull A hv)).mpr ⟨_,a.solves (x := x) ?_,?_,?_⟩⟩
  · refine ⟨hx.ac,?_⟩
    filter_upwards [hx.der,ae_time.mpr (ae_of_all _ fun _ h => h)] with r hr hr'
    rwa [damp_eq (hz _ hr')]
  · intro g
    exact ne (funext fun i => by simpa using congrFun g (e i))
  intro t ht
  rw [show (x t ∘ e.symm) ∘ e = x t by ext; simp]
  exact cost_zero.mpr (hz _ ht)

end SwitchingUES.Supplement.Dynamics
