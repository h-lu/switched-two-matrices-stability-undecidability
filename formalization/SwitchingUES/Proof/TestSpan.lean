module

public import SwitchingUES.Proof.Germ

/-! Determinant charts for algebraic tests and their linearizations. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


open Waves
namespace Probe
variable {A K : Type} {D : Probe A I} {S : Set A} {f g : A → ℂ}

namespace Has

theorem add (h : D.Has f) (k : D.Has g) : D.Has (fun u => f u + g u) :=
  let ⟨_,hf⟩ := h; let ⟨_,hg⟩ := k; (hf.add hg).has

theorem sub (h : D.Has f) (k : D.Has g) : D.Has (fun u => f u - g u) :=
  let ⟨_,hf⟩ := h; let ⟨_,hg⟩ := k; (hf.sub hg).has

theorem mul (h : D.Has f) (k : D.Has g) : D.Has (fun u => f u * g u) :=
  let ⟨_,hf⟩ := h; let ⟨_,hg⟩ := k; (hf.mul hg).has

theorem inv (h : D.Has f) (e : f D.x ≠ 0) : D.Has (fun u => (f u)⁻¹) :=
  let ⟨_,hf⟩ := h; (hf.inv e).has

theorem pow (h : D.Has f) (m : ℕ) : D.Has (fun u => f u ^ m) := by
  induction m with
  | zero => simpa using D.one.has
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem sum {F : J → A → ℂ} (s : Finset J) (h : ∀ i ∈ s, D.Has (F i)) :
    D.Has (fun u => ∑ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero.has
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem prod {F : J → A → ℂ} (s : Finset J) (h : ∀ i ∈ s, D.Has (F i)) :
    D.Has (fun u => ∏ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.one.has
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem eval {p : A → J → ℂ} (h : ∀ i, D.Has (fun u => p u i)) (F : QPoly J) :
    D.Has (fun u => aeval (p u) F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using (D.rat r).has
  | add f g h k => simp only [map_add]; exact h.add k
  | mul_X f i hf => simp only [map_mul,aeval_X]; exact hf.mul (h i)

variable [Fintype J] [DecidableEq J]

theorem det {M : A → Matrix J J ℂ} (h : ∀ i j, D.Has (fun u => M u i j)) :
    D.Has (fun u => (M u).det) := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  exact mul (by simpa using (D.rat (↑(Equiv.Perm.sign σ) : ℤ)).has) (prod _ fun i _ => h _ _)

theorem solve {M : A → Matrix K J ℂ} {y : A → K → ℂ}
    (h : ∀ i j, D.Has (fun u => M u i j)) (hy : ∀ i, D.Has (fun u => y u i))
    {r : J → K} (hr : minor r (M D.x) ≠ 0) (j : J) :
    D.Has (fun u => solveMinor r (M u) (y u) j) := by
  have hm : D.Has (fun u => minor r (M u)) := det (M := fun u => pick r (M u)) fun i l => h _ _
  simp only [solveMinor,Pi.smul_apply,smul_eq_mul,nums,Matrix.cramer_apply]
  apply (hm.inv hr).mul
  apply det
  intro i l
  simp only [Matrix.updateCol_apply]
  split
  · exact hy _
  · exact h _ _

end Has

theorem Tests.eq (h : D.Tests S) (hf : D.Has f) (hg : D.Has g)
    (e : ∀ u ∈ S, f u = g u) : f D.x = g D.x := by
  obtain ⟨_,k⟩ := hf.sub hg
  exact sub_eq_zero.mp (h.germ k fun u hu => sub_eq_zero.mpr (e u hu)).1

variable [Fintype J] [DecidableEq J] [Fintype K] {M : A → Matrix K J ℂ} {y : A → K → ℂ}

theorem Tests.recover (h : D.Tests S)
    (hm : ∀ i j, D.Has (fun u => M u i j)) (hy : ∀ i, D.Has (fun u => y u i))
    (hi : Function.Injective (M D.x).mulVec)
    (e : ∀ u ∈ S, ∃ c, y u = (M u).mulVec c) :
    ∃ (T : Set A) (c : A → J → ℂ), T ⊆ S ∧ D.Tests T ∧
      (∀ j, D.Has (fun u => c u j)) ∧
      (∀ u ∈ T, ∀ b, y u = (M u).mulVec b → c u = b) ∧
      (∀ u ∈ T, y u = (M u).mulVec (c u)) := by
  obtain ⟨r,hr⟩ := full_rows hi
  have hd : D.Has (fun u => minor r (M u)) :=
    Has.det (M := fun u => pick r (M u)) fun i j => hm _ _
  let c (u : A) := solveMinor r (M u) (y u)
  let T := {u ∈ S | minor r (M u) ≠ 0}
  have hu : ∀ u ∈ T, ∀ b, y u = (M u).mulVec b → c u = b := by
    intro u ht b hb
    unfold c
    rw [hb,solve_minor ht.2]
  refine ⟨T,c,fun _ h => h.1,h.restrict hd hr,Has.solve hm hy hr,hu,?_⟩
  intro u ht
  obtain ⟨b,hb⟩ := e u ht.1
  rw [hu u ht b hb,hb]

theorem Tests.span (h : D.Tests S)
    (hm : ∀ i j, D.Has (fun u => M u i j)) (hy : ∀ i, D.Has (fun u => y u i))
    (hi : Function.Injective (M D.x).mulVec)
    (e : ∀ u ∈ S, ∃ c, y u = (M u).mulVec c) :
    ∃ c, y D.x = (M D.x).mulVec c := by
  obtain ⟨T,c,_,ht,hc,_,hu⟩ := h.recover hm hy hi e
  refine ⟨c D.x,funext fun i => ht.eq (hy i) (g := fun u => (M u).mulVec (c u) i) ?_
    (fun u h => congrFun (hu u h) i)⟩
  exact Has.sum (F := fun j u => M u i j * c u j) _ fun j _ => (hm i j).mul (hc j)

end Probe
end SwitchingUES.Tensors
