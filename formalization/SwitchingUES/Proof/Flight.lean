module

public import SwitchingUES.Proof.ComplexAC

/-! Complex solutions of the driven planes. All energies and covariance statements refer to the given real law. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Pencils

variable {n : ℕ}

abbrev PathP (n : ℕ) := ℝ → Ax n → ℂ

def sense (x : Ax n → ℂ) := ∑ i, x (i,false)
def dot (x y : Ax n → ℂ) := ∑ i, x i * y i
def energy (x : Ax n → ℂ) (z : ℂ) := dot x x + z*z

def Bank.dr (U : Bank n) (v : ℝ) (x : Ax n → ℂ) (z : ℂ) (i : Ax n) :=
  U.rotate x i + pin i * ((v:ℂ) * z)

structure Flight (U : Bank n) (v : Law) (x : PathP n) (z : Trace) : Prop where
  px : ∀ i, CReg (fun t => x t i)
  pz : CReg z
  dx : ∀ᵐ t ∂time, ∀ i, HasDerivAt (fun r => x r i) (U.dr (v t) (x t) (z t) i) t
  dz : ∀ᵐ t ∂time, HasDerivAt z (-((v t : ℂ)*sense (x t))) t

variable {U : Bank n} {v : Law} {x y : PathP n} {z w : Trace} {t : ℝ}

theorem Flight.sub (a : Flight U v x z) (b : Flight U v y w) :
    Flight U v (fun t => x t - y t) (fun t => z t - w t) := by
  refine ⟨fun i => (a.px i).sub (b.px i),a.pz.sub b.pz,?_,?_⟩
  · filter_upwards [a.dx,b.dx] with u h k
    intro i
    convert (h i).sub (k i) using 1
    rcases i with ⟨i,_|_⟩ <;> simp [Bank.dr,Bank.rotate,pin] <;> ring
  · filter_upwards [a.dz,b.dz] with u h k
    convert h.sub k using 1
    simp [sense,Finset.sum_sub_distrib]; ring

theorem Flight.scale (a : Flight U v x z) (c : ℂ) :
    Flight U v (fun t => c • x t) (fun t => c * z t) := by
  refine ⟨fun i => (a.px i).scale _,a.pz.scale _,?_,?_⟩
  · filter_upwards [a.dx] with u h
    intro i
    convert (h i).const_mul c using 1
    rcases i with ⟨i,_|_⟩ <;> simp [Bank.dr,Bank.rotate,pin] <;> ring
  · filter_upwards [a.dz] with u h
    convert h.const_mul c using 1
    simp [sense,← Finset.mul_sum]; ring

theorem Flight.star (a : Flight U v x z) :
    Flight U v (fun t i => conj (x t i)) (fun t => conj (z t)) := by
  refine ⟨fun i => (a.px i).star,a.pz.star,?_,?_⟩
  · filter_upwards [a.dx] with u h
    intro i
    convert conj_der (h i) using 1
    rcases i with ⟨i,_|_⟩ <;> simp [Bank.dr,Bank.rotate,pin]
  · filter_upwards [a.dz] with u h
    simpa [sense] using conj_der h

theorem Bank.transfer (U : Bank n) (x y : Ax n → ℂ) (v : ℝ) (z w : ℂ) :
    (∑ i, (U.dr v x z i * y i + x i * U.dr v y w i)) +
      (-((v:ℂ) * sense x) * w + z * -((v:ℂ) * sense y)) = 0 := by
  rw [Fintype.sum_prod_type,sense,sense,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro a _
  simp [Bank.dr,Bank.rotate,pin]; ring

theorem Flight.pairing (a : Flight U v x z) (b : Flight U v y w) (ht : 0 ≤ t) :
    dot (x t) (y t) + z t * w t = dot (x 0) (y 0) + z 0 * w 0 := by
  have h := (CReg.sum Finset.univ (fun i r => x r i * y r i)
    (fun i => (a.px i).mul (b.px i))).add (a.pz.mul b.pz)
  apply h.fixed _ ht
  filter_upwards [a.dx,b.dx,a.dz,b.dz] with u dx dy dz dw
  rw [← U.transfer (x u) (y u) (v u) (z u) (w u)]
  exact (HasDerivAt.fun_sum (A := fun i r => x r i * y r i)
    (fun i _ => (dx i).mul (dy i))).add (dz.mul dw)

theorem Flight.fixed (a : Flight U v x z) (ht : 0 ≤ t) :
    energy (x t) (z t) = energy (x 0) (z 0) := a.pairing a ht

def size (x : Ax n → ℂ) (z : ℂ) := ∑ i, Complex.normSq (x i) + Complex.normSq z

theorem size_eq (x : Ax n → ℂ) (z : ℂ) :
    (size x z : ℂ) = dot x (fun i => conj (x i)) + z * conj z := by
  simp [size,dot,Complex.mul_conj]

theorem size_zero {p : Ax n → ℂ} {c : ℂ} (he : size p c = 0) : p = 0 ∧ c = 0 := by
  have a : ∀ i ∈ (Finset.univ : Finset (Ax n)), 0 ≤ Complex.normSq (p i) :=
    fun _ _ => Complex.normSq_nonneg _
  obtain ⟨b,d⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg a)
    (Complex.normSq_nonneg c)).mp he
  exact ⟨funext fun i => Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg a).mp b i (Finset.mem_univ _)),
    Complex.normSq_eq_zero.mp d⟩

theorem Flight.size (a : Flight U v x z) (ht : 0 ≤ t) :
    Waves.size (x t) (z t) = Waves.size (x 0) (z 0) := by
  apply Complex.ofReal_injective
  rw [size_eq,size_eq]
  exact a.pairing a.star ht

theorem Flight.vanish (a : Flight U v x z) (ht : 0 ≤ t) (hx : x t = 0) (hz : z t = 0) :
    ∀ r, 0 ≤ r → x r = 0 ∧ z r = 0 := by
  intro r hr
  apply size_zero
  rw [a.size hr,← a.size ht,hx,hz]
  simp [Waves.size]

theorem Flight.agree (a : Flight U v x z) (b : Flight U v y w) (ht : 0 ≤ t)
    (hx : x t = y t) (hz : z t = w t) : ∀ r, 0 ≤ r → x r = y r ∧ z r = w r := by
  intro r hr
  obtain ⟨h,k⟩ := (a.sub b).vanish ht (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hz) _ hr
  exact ⟨sub_eq_zero.mp h,sub_eq_zero.mp k⟩

end SwitchingUES.Waves
