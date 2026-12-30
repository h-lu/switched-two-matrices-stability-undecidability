module

public import SwitchingUES.Proof.Reading

/-! The finite normalized clock has no nonzero first variations under the linearized membership equations. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Pencils
variable {n k : ℕ}
namespace Setup
variable (B : Setup n k) {p q : Phase} {t : ℝ} {v : Law} {x y : PathP n} {z w : Trace}


def Varies (p : Phase) (x y : PathP n) (a : ℂ) :=
  ∀ r : ℝ, 0 < r → p.move r true ≠ 0 →
    ∀ b, x r = B.position (p.move r) b →
      ∃ c, y r - a • B.speed (p.move r) b = (B.M (p.move r)).mulVec c

theorem simple {a : ℂ} (hp : p.circle) (hx : Flight B.U v x z)
    (hy : Flight B.U v y w) (hf : B.Fits p x) (hg : B.Varies p x y a) :
    a = 0 ∧ y 0 = 0 ∧ w 0 = 0 := by
  obtain ⟨t,ht,hw⟩ := hp.regular (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨b,hb⟩ := B.read hp ht hw hx.driven hf
  have h := B.signal ht hx hb
  have k := hy.driven.sub ((B.speed_driven p b).scale a)
  have u : ∀ᶠ r in 𝓝 t, ∃ c, y r - a • B.speed (p.move r) b = (B.M (p.move r)).mulVec c := by
    filter_upwards [hb,lt_mem_nhds ht,(p.cont true).continuousAt.eventually_ne hw]
      with r he hr hq using hg r hr hq b he
  obtain ⟨c,hc⟩ := B.in_span hp ht hw k u
  have e : Signal B.U v t y w (B.S.tangent n p b c a) := by
    refine ⟨ht,hy,by rw [B.span]; exact B.S.tangent_band B.big _ _ _ _,?_⟩
    filter_upwards [hc] with r hr
    apply Eq.trans (sub_eq_iff_eq_add'.mp hr)
    rw [B.speed_move,B.M_move,Gain.tangent,jets_add,jets_smul,map_add,map_smul]
  have d := B.S.pilot B.big hp b
  have hn := d.pos
  have u := d.tangent h e
    (B.S.tangent_coeff B.big p b c a (by unfold bandSize; omega)) (by
      rw [B.S.tangent_coeff B.big p b c a (by unfold bandSize; omega)]
      push_cast; rfl) (B.S.tangent_mean hp b c a n)
  exact ⟨(mul_eq_zero.mp u.1).resolve_right Complex.I_ne_zero,u.2⟩

end Setup
end SwitchingUES.Waves
