module

public import SwitchingUES.Proof.Cramer

/-! A driven state in a moving column space has locally constant coefficients whenever adjoining the force direction preserves independence. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Matrix
variable {n : ℕ} {U : Bank n} {x y : PathP n} {t : ℝ}

def VDer (U : Bank n) (x : PathP n) (t : ℝ) (a : ℂ) :=
  ∀ i, HasDerivAt (fun s => x s i) (U.rotate (x t) i + pin i * a) t

structure Driven (U : Bank n) (x : PathP n) : Prop where
  ac : ∀ i, CReg (fun t => x t i)
  der : ∀ᵐ t ∂time, ∃ a, VDer U x t a

theorem Flight.driven {v : Pencils.Law} {z : Trace} (h : Flight U v x z) : Driven U x :=
  ⟨h.px,h.dx.mono fun t e => ⟨(v t:ℂ) * z t,e⟩⟩

theorem Driven.sub (h : Driven U x) (e : Driven U y) :
    Driven U (fun t => x t - y t) := by
  refine ⟨fun i => (h.ac i).sub (e.ac i),?_⟩
  filter_upwards [h.der,e.der] with t hx hy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a-b,fun i => ?_⟩
  convert (ha i).sub (hb i) using 1
  rcases i with ⟨i,_|_⟩ <;> simp [Bank.rotate] <;> ring

theorem Driven.scale (h : Driven U x) (a : ℂ) :
    Driven U (fun t => a • x t) := by
  refine ⟨fun i => (h.ac i).scale _,?_⟩
  filter_upwards [h.der] with t hx
  obtain ⟨b,hb⟩ := hx
  refine ⟨a*b,fun i => ?_⟩
  convert (hb i).const_mul a using 1
  rcases i with ⟨i,_|_⟩ <;> simp [Bank.rotate] <;> ring

variable {J : Type} [Fintype J]

def Apart (M : Matrix (Ax n) J ℂ) :=
  ∀ c (a : ℂ), M.mulVec c = a • pin → c = 0

theorem Apart.injective {M : Matrix (Ax n) J ℂ} (a : Apart M) : Function.Injective M.mulVec := by
  intro x y e
  exact sub_eq_zero.mp (a (x-y) 0 (by rw [mulVec_sub,e,sub_self,zero_smul]))

theorem combine_der {M : ℝ → Matrix (Ax n) J ℂ} {c : ℝ → J → ℂ} {b d : J → ℂ}
    (h : ∀ j, VDer U (fun r i => M r i j) t (b j))
    (e : ∀ j, HasDerivAt (fun r => c r j) (d j) t) (i : Ax n) :
    HasDerivAt (fun r => (M r).mulVec (c r) i)
      (U.rotate ((M t).mulVec (c t)) i + pin i * (b ⬝ᵥ c t) + (M t).mulVec d i) t := by
  have a := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j r => M r i j * c r j)
    (A' := fun j => (U.rotate (fun m => M t m j) i + pin i * b j) * c t j + M t i j * d j)
    (fun j _ => (h j i).mul (e j))
  convert a using 1
  · rfl
  rcases i with ⟨i,_|_⟩
  · simp only [Bank.rotate,Bool.false_eq_true,ite_false,mulVec,dotProduct,Finset.mul_sum,
      ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Bank.rotate,ite_true,mulVec,dotProduct,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem locally_fixed {M : ℝ → Matrix (Ax n) J ℂ}
    (ht : 0 < t) (hx : Driven U x) (h : ∀ j, Driven U (fun r i => M r i j))
    (hr : ∀ᶠ r in 𝓝 t, Apart (M r)) (he : ∀ᶠ r in 𝓝 t, ∃ c, x r = (M r).mulVec c) :
    ∃ c, ∀ᶠ r in 𝓝 t, x r = (M r).mulVec c := by
  classical
  obtain ⟨c,hc,eq⟩ := local_solution ht (fun i j => (h j).ac i) hx.ac
    hr.self_of_nhds.injective he
  let d (r : ℝ) (j : J) := deriv (fun u => c u j) r
  have a : ∀ᶠ r in near t, ∀ j, HasDerivAt (fun u => c u j) 0 r := by
    filter_upwards [near_time ht hx.der,near_time ht (ae_all_iff.mpr fun j => (h j).der),
      localize hr, localize (eventually_eventually_nhds.mpr eq),
      eventually_all.mpr (fun j => (hc j).der)] with r hx' h' ha he hd
    obtain ⟨z,hz⟩ := hx'
    choose b hb using h'
    have u : (M r).mulVec (d r) = (z - b ⬝ᵥ c r) • pin := by
      funext i
      have h₁ : HasDerivAt (fun u => x u i)
          (U.rotate ((M r).mulVec (c r)) i + pin i * (b ⬝ᵥ c r) + (M r).mulVec (d r) i) r :=
        (combine_der (M := M) (d := d r) hb hd i).congr_of_eventuallyEq
          (he.mono fun _ hu => congrFun hu i)
      have e := (hz i).unique h₁
      rw [he.self_of_nhds] at e
      rw [Pi.smul_apply,smul_eq_mul]
      linear_combination -e
    have b0 := ha _ _ u
    intro j
    have e : d r j = 0 := congrFun b0 j
    exact e ▸ (show HasDerivAt (fun u => c u j) (d r j) r from hd j)
  have k : ∀ᶠ r in 𝓝 t, ∀ j, c r j = c t j :=
    eventually_all.mpr fun j => (hc j).const (a.mono fun _ hr => hr j)
  refine ⟨c t,?_⟩
  filter_upwards [eq,k] with r e u
  rw [e,funext u]

end SwitchingUES.Waves
