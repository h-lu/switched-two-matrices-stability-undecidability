module

public import SwitchingUES.Proof.Contact

/-! An explicit sequence of rational gains and integer frequencies. In the joint limit the normalized forcing operator approaches the identity and all state coordinates vanish. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves


open Tensors MvPolynomial

variable {n k : ℕ}

def largeBank (n m : ℕ) (h : 0 < n) : Bank n where
  N := bandSize n
  w i := 2 * (bandSize n + m + 1) * (i.val+1)
  high i := by
    have u := Nat.mul_le_mul_left (2*(bandSize n+m+1)) (show 1 ≤ i.val+1 by omega)
    omega
  inj := fun _ _ e => Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left
    (by omega : 0 < 2*(bandSize n+m+1)) e))
  even i := ⟨(bandSize n+m+1)*(i.val+1),by ring⟩
  base := ⟨0,h⟩

def gains (m : ℕ) : Gain where
  eps := 1/32
  eta := ((m:ℚ)+1)⁻¹
  he := by norm_num
  hb := by positivity

def family (hl : large n k) (m : ℕ) : Setup n k where
  U := largeBank n m (by unfold large at hl; omega)
  S := gains m
  big := hl
  span := rfl

namespace Limit
variable {A : Type} {f : Filter A} {m : A → ℕ} {F : A → Jet} {g : Jet} {p : A → Phase} {q : Phase}

theorem freq (hl : large n k) (hm : Tendsto m f atTop) (i : Fin n) :
    Tendsto (fun a => (((family hl (m a)).U.w i:ℂ))⁻¹) f (𝓝 0) := by
  have u : Tendsto (fun a => (family hl (m a)).U.w i) f atTop := by
    apply tendsto_atTop_mono _ hm
    intro a
    change m a ≤ 2 * (bandSize n + m a + 1) * (i.val+1)
    have le := Nat.mul_le_mul_left (2*(bandSize n+m a+1)) (show 1 ≤ i.val+1 by omega)
    omega
  have v : Tendsto (fun a => ((family hl (m a)).U.w i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp u
  simpa using (tendsto_inv_atTop_zero.comp v).ofReal

theorem eta (hm : Tendsto m f atTop) :
    Tendsto (fun a => ((gains (m a)).eta : ℂ)) f (𝓝 0) := by
  have u : Tendsto (fun a => (m a:ℝ)+1) f atTop :=
    tendsto_atTop_mono (fun a => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp hm)
  simpa [gains] using (tendsto_inv_atTop_zero.comp u).ofReal

theorem tune (hl : large n k) (hm : Tendsto m f atTop)
    (hF : ∀ j, Tendsto (fun a => F a j) f (𝓝 (g j))) (s : Finset (Fin n)) (j : ℕ) :
    Tendsto (fun a => (family hl (m a)).U.tune s j (F a)) f (𝓝 (g j)) := by
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using hF j
  | insert i s hi ih =>
    have h := (ih j).add ((ih (j+2)).mul ((freq hl hm i).pow 2))
    simpa only [Bank.tune_cons _ hi,div_eq_mul_inv,← inv_pow,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero] using h

theorem state (hl : large n k) (hm : Tendsto m f atTop)
    (hF : ∀ j, Tendsto (fun a => F a j) f (𝓝 (g j))) (i : Ax n) :
    Tendsto (fun a => (family hl (m a)).U.state (F a) i) f (𝓝 0) := by
  rcases i with ⟨i,_|_⟩
  · simpa only [Bank.state_f,div_eq_mul_inv,← inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero]
      using (tune hl hm hF (Finset.univ.erase i) 1).mul ((freq hl hm i).pow 2)
  · simpa only [Bank.state_t,div_eq_mul_inv,mul_zero] using
      (tune hl hm hF (Finset.univ.erase i) 0).mul (freq hl hm i)

theorem poly {I : Type} {x : A → I → ℂ} {y : I → ℂ}
    (h : ∀ i, Tendsto (fun a => x a i) f (𝓝 (y i))) (P : QPoly I) :
    Tendsto (fun a => aeval (x a) P) f (𝓝 (aeval y P)) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; exact tendsto_const_nhds
  | add F G a b => simp only [map_add]; exact a.add b
  | mul_X F i a => simp only [map_mul,aeval_X]; exact a.mul (h i)

theorem waveJets (hp : ∀ b, Tendsto (fun a => p a b) f (𝓝 (q b))) (P : Ang) (j : ℕ) :
    Tendsto (fun a => jets 0 (wave (p a) P) j) f (𝓝 (jets 0 (wave q P) j)) := by
  simp only [wave_jet,Phase.start]; exact poly hp _

end Limit
end SwitchingUES.Waves
