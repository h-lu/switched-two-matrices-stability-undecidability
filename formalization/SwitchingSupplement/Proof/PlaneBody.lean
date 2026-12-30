module

public import SwitchingSupplement.Proof.Body

/-! The Euclidean realization tests all parameters with one common denominator. Its extra rows are multiplied by the control. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Plane


open Pencils
open scoped Classical
variable {p : ℕ} {I J O : Type} [Fintype I] [Fintype J]

abbrev Out (p : ℕ) (O : Type) := O ⊕ Fin p

def body (S : Detector p I J O) (s : Point p) : Body I (Out p O) :=
  ⟨S.K,fun v => Sum.elim S.C (fun i x => v * (S.d i x - s i * S.d₀ x))⟩

variable {S : Detector p I J O} {s : Point p} {v : Law} {x : ℝ → Vec I}

theorem quiet (h : (body S s).silent v x) : S.Quiet v x :=
  ⟨h.1,fun t ht j => Body.vanish h.1.ac (S.ratC j) (h.2.mono fun _ a => a (.inl j)) t ht⟩

theorem circuit {K : Set (Point p)} (he : S.Exact K) : (body S s).Circuit (s ∈ K) := by
  constructor
  · rintro v hv ⟨x,h,hn⟩
    obtain ⟨nr,ρ,hρ,T,hg⟩ := he.recover _ hv _ (quiet h) hn
    obtain ⟨a,ha⟩ := hg.spans _ (quiet h)
    have ne : a ≠ 0 := fun e => hn (by rw [ha _ le_rfl,e,zero_smul])
    refine ⟨nr,?_⟩
    suffices ρ = s by rwa [← this]
    funext i
    by_contra b
    apply hg.movingD
    filter_upwards [h.2,ae_time_ge] with t ht ht'
    have e := ht (.inr i)
    change v t * (S.d i (x t) - s i * S.d₀ (x t)) = 0 at e
    rw [ha _ ht',(S.ratD i).scale,S.rat₀.scale,hg.readout t ht' i] at e
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero ne (sub_ne_zero.mpr b))
    linear_combination e
  intro hs
  obtain ⟨v,hv,y,g⟩ := he.realize _ hs
  refine ⟨_,hv,y,⟨g.motion,?_⟩,g.ne⟩
  filter_upwards [ae_time_ge] with t ht
  rintro (j|i)
  · exact g.output _ ht j
  change v t * (S.d i (y t) - s i * S.d₀ (y t)) = 0
  rw [g.readout t ht i,sub_self,mul_zero]

theorem balanced (S : Detector p I J O) (s : Point p) : (body S s).Balanced 1 1 := by
  refine ⟨by norm_num,by norm_num,?_,fun _ _ _ e => (e rfl).elim,?_,S.skew 0⟩
  · intro r x; simpa only [body,Pi.one_apply,one_mul] using S.skew r x
  rintro r (o|i) x
  · exact (S.ratC o).on_basis x
  change r * (S.d i x - s i * S.d₀ x) =
    ∑ j, r * (S.d i (pin j) - s i * S.d₀ (pin j)) * x j
  rw [(S.ratD i).on_basis x,S.rat₀.on_basis x]
  simp only [Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,mul_sub,mul_assoc]

end SwitchingUES.Supplement.Plane
