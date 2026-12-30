module

public import SwitchingSupplement.Proof.Fabric
public import SwitchingSupplement.Proof.Decode
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The constant zero-input law is periodic. Its exponential trajectory rules out a proper invariant subspace containing all output rows. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


open Pencils Dynamics
open scoped Classical
variable {I O : Type} [Fintype I] [Fintype O]

variable {S : Body I O} {P : Prop}

def initial (S : Body I O) : Matrix I I ℝ := Matrix.of fun i j => S.K 0 (pin j) i
def output (S : Body I O) (o : O) (i : I) := S.C 0 o (pin i)

def Observed (S : Body I O) :=
  ∀ U : Submodule ℝ (Vec I), (∀ o, output S o ∈ U) →
    (∀ x ∈ U, (initial S).transpose.mulVec x ∈ U) → U = ⊤

omit [Fintype O] in
theorem functional (f : Module.Dual ℝ (Vec I)) (x : Vec I) : f x = x ⬝ᵥ (fun i => f (pin i)) := by
  have eq : x = ∑ i, x i • pin i := by
    ext j
    simp [Finset.sum_apply,pin,mul_ite]
  conv_lhs => rw [eq]
  simp [dotProduct,map_sum]

variable {n : ℕ}

def annihilator (U : Submodule ℝ (Vec I)) (e : I ≃ Fin n) : Submodule ℝ (State n) where
  carrier := {x | ∀ y ∈ U, y ⬝ᵥ (x ∘ e) = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun {x z} hx hz y hy => by
    change y ⬝ᵥ (x ∘ e + z ∘ e) = 0
    rw [dotProduct_add,hx _ hy,hz _ hy,add_zero]
  smul_mem' := fun a x hx y hy => by
    change y ⬝ᵥ (a • (x ∘ e)) = 0
    rw [dotProduct_smul,hx _ hy,smul_zero]

omit [Fintype O] in
theorem observe_constant (c : S.Circuit P)
    (k : ∀ x, (initial S).mulVec x = S.K 0 x) (a : ∀ o x, S.C 0 o x = output S o ⬝ᵥ x) :
    Observed S := by
  intro U b h
  by_contra ne
  obtain ⟨f,hf,ef⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr ne) inferInstance
  let e := Fintype.equivFin I
  let z : State (Fintype.card I) := fun j => f (pin (e.symm j))
  let M := matrix e S.K 0
  have r (x : State (Fintype.card I)) : M.mulVec x ∘ e = (initial S).mulVec (x ∘ e) := by
    ext i
    change (∑ j, M (e i) j * x j) = _
    rw [← e.sum_comp]
    simp only [M,Dynamics.matrix,Matrix.of_apply,Equiv.symm_apply_apply]
    rfl
  have p (l : ℕ) : (M^l).mulVec z ∈ annihilator U e := by
    induction l with
    | zero =>
      rw [pow_zero,Matrix.one_mulVec]
      intro y hy
      rw [show z ∘ e = fun i => f (pin i) by ext; simp [z],← functional]
      exact (Submodule.mem_bot ℝ).mp (ef ▸ Submodule.mem_map_of_mem hy)
    | succ l ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      intro y hy
      rw [r,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
      exact ih _ (h _ hy)
  let x (t : ℝ) := (Single.expAt M t).mulVec z
  have g := Single.expAt_solves M z
  have hv : Control (fun _ => 0) := ⟨aemeasurable_const,.of_forall fun _ => ⟨le_rfl,by norm_num⟩⟩
  have silent : S.silent (fun _ => 0) (fun t => x t ∘ e) := by
    refine ⟨⟨fun i T ht => index_ac (g.1 _ ht) (e i),?_⟩,.of_forall fun t o => ?_⟩
    · filter_upwards [g.2] with t ht
      rw [← k,← r]
      exact fun i => index_derivative ht (e i)
    rw [a]
    exact (Strict.exp_mem _ p t) _ (b o)
  have nz : x 0 ∘ e ≠ 0 := by
    intro h0
    have eq : (fun i => f (pin i)) = 0 := by simpa [x,z,Function.comp_def] using h0
    apply hf
    apply LinearMap.ext
    intro y
    rw [functional,eq,dotProduct_zero]; rfl
  exact (c.decode _ hv ⟨_,silent,nz⟩).1 ⟨1,one_pos,.of_forall fun _ => rfl⟩

omit [Fintype O] in
theorem observed {p : ℕ} {U : Point p → Body I O} (a : Pattern U)
    {s : Point p} {w : Vec I} {u : Vec O} (b : (U s).Balanced w u) (c : (U s).Circuit P) :
    Observed (U s) :=
  observe_constant c (fun x => funext fun i => ((a.free i).basis s 0 x).symm) (b.basis 0)

end SwitchingUES.Supplement.Tag
