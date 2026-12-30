module

public import SwitchingUES.Proof.RationalPhase

/-! Transfer of membership, the directed real edge and the full linearized membership equation at a finite regular phase. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace SwitchingUES.Waves

open Tensors MvPolynomial
variable {n k : ℕ} {B : Setup n k} {E : EdgeSystem k} {p q : Phase}
namespace Lens
variable {L : Lens n} {x : Ax n → ℂ} {z τ h : ℂ}


def regularSamples (B : Setup n k) (E : EdgeSystem k) := {u ∈ B.samples E | u base ≠ 0}

theorem on_samples {u : Panel n} (hu : u ∈ regularSamples B E) :
    ∃ b, Valid E b ∧ readP u = B.position (clockAt none u) (cx b) := by
  rcases hu with ⟨⟨c,q,w,r,b,_,_,hb,hw,rfl⟩,e⟩
  exact ⟨b,hb,by rw [scaled_P e,scaled_clock (i := none) e,hw]⟩

theorem Accept.slots (ha : L.Accept B E) (ey : L.y = showAt x z p)
    (hp : p.circle) (hw : p true ≠ 0) :
    ∃ (T : Set (Panel n)) (c : Panel n → Slot k → ℂ), L.D.Tests T ∧
      (∀ j, L.D.Has (fun u => c u j)) ∧
      (∀ u ∈ T, readP u = B.position (clockAt none u) (c u)) ∧
      (∀ u ∈ T, ∃ b, Valid E b ∧ c u = cx b) := by
  have he : L.y base ≠ 0 := by simp [ey]
  have hq := L.has_clock (i := none) he
  have hm (i j) : L.D.Has (fun u => B.M (clockAt none u) i j) := has_state hq _ _ i
  let y (u : Panel n) := readP u - B.G (clockAt none u)
  have hy (i) : L.D.Has (fun u => y u i) :=
    ((L.var' _).mul ((L.var' _).inv he)).sub (has_state hq _ _ _)
  have hg : L.D.Tests (regularSamples B E) := Probe.Tests.restrict ha (L.var' _) he
  have e (u) (b : Data k) (hb : readP u = B.position (clockAt none u) (cx b)) :
      y u = (B.M (clockAt none u)).mulVec (cx b) := by
    rw [show y u = readP u - B.G (clockAt none u) from rfl,hb,Setup.position,add_sub_cancel_left]
  obtain ⟨T,c,hs,ht,hc,hv,hu⟩ := hg.recover (M := fun u => B.M (clockAt none u)) (y := y)
    hm hy (by rw [show L.D.x = L.y from rfl,ey,get_clock]; exact B.injective _ hp hw)
    (fun u h => by obtain ⟨b,_,hb⟩ := on_samples h; exact ⟨_,e u b hb⟩)
  refine ⟨T,c,ht,hc,fun u h => sub_eq_iff_eq_add'.mp (hu u h),fun u h => ?_⟩
  obtain ⟨b,hb,eq⟩ := on_samples (hs h)
  exact ⟨b,hb,hv u h _ (e _ _ eq)⟩

theorem Accept.finite (ha : L.Accept B E) (ey : L.y = showAt x z p)
    (hp : p.circle) (hw : p true ≠ 0) :
    ∃ c, x = B.position p c ∧ ∀ b, c = cx b → Valid E b := by
  obtain ⟨T,c,ht,hc,hu,hb⟩ := ha.slots ey hp hw
  have he : L.y base ≠ 0 := by simp [ey]
  have hq := L.has_clock (i := none) he
  refine ⟨c L.y,?_,?_⟩
  · have e (i) : readP L.y i = B.position (clockAt none L.y) (c L.y) i := by
      apply ht.eq (f := fun u => readP u i)
        (g := fun u => B.position (clockAt none u) (c u) i)
        ((L.var' _).mul ((L.var' _).inv he)) _ (fun u h => congrFun (hu u h) i)
      exact (has_state hq B.U (B.S.guidePoly n) i).add
        (Probe.Has.sum (F := fun j u => B.M (clockAt none u) i j * c u j)
          Finset.univ (fun j _ => (has_state hq B.U (B.S.columnPoly n j) i).mul (hc j)))
    have eq := funext e
    rwa [show clockAt none L.y = p by rw [ey,get_clock],
      show readP L.y = x by rw [ey,get_P]] at eq
  · intro b eq
    obtain ⟨f,hf⟩ := valid_test E
    apply (hf b).mpr
    rw [← eq]
    refine ht.eq (g := fun _ => 0) (Probe.Has.eval hc f) L.D.zero.has fun u h => ?_
    obtain ⟨d,hd,eu⟩ := hb u h
    rw [eu]; exact (hf d).mp hd

theorem variation {c : Panel n → Slot k → ℂ} {e : Slot k → ℂ} {a : ℂ}
    (hq : ∀ b, L.D.Germ (fun u => clockAt none u b) (a * (clockAt none L.y).vel b))
    (hc : ∀ j, L.D.Germ (fun u => c u j) (e j))
    (B : Setup n k) (i : Ax n) :
    L.D.Germ (fun u => B.position (clockAt none u) (c u) i)
      ((a • B.speed (clockAt none L.y) (c L.y) +
        (B.M (clockAt none L.y)).mulVec e) i) := by
  have f (j) := (angular_state hq B.U (B.S.columnPoly n j) i).mul (hc j)
  have u := (angular_state hq B.U (B.S.guidePoly n) i).add
    (Probe.Germ.sum (F := fun j u => B.M (clockAt none u) i j * c u j)
      (d := fun j => a * B.U.stateAt (angular (B.S.columnPoly n j)) (clockAt none L.y) i *
        c L.y j + B.M (clockAt none L.y) i j * e j) Finset.univ fun j _ => f j)
  refine u.congr (fun _ => rfl) ?_
  simp only [Setup.speed,Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Finset.sum_add_distrib,mul_add,Finset.mul_sum,add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Accept.varies {y : Ax n → ℂ} {a w : ℂ} (ha : L.Accept B E)
    (ey : L.y = showAt x z p) (hp : p.circle) (hw : p true ≠ 0)
    (ed : L.d = derivative x z p y w a)
    (b : Slot k → ℂ) (eb : x = B.position p b) :
    ∃ d, y - a • B.speed p b = (B.M p).mulVec d := by
  obtain ⟨T,c,ht,hc,hu,_⟩ := ha.slots ey hp hw
  choose e he using hc
  have hb : L.D.Germ (fun u => (u base)⁻¹) 0 := by
    have hi : L.y base = 1 := by simp [ey]
    have dh : L.d base = 0 := by simp [ed,derivative,panel,square,base]
    simpa only [dh,neg_zero,zero_div] using (L.var base).inv (hi.trans_ne one_ne_zero)
  have hq (j) : L.D.Germ (fun u => clockAt none u j) (a * (clockAt none L.y).vel j) := by
    refine ((L.var (none,some j)).mul hb).congr (fun _ => rfl) ?_
    rw [show L.D.x = L.y from rfl,ey,get_clock,show_base]
    simp [ed,derivative,panel,square]
  have hx (i) : L.D.Germ (fun u => readP u i) (y i) := by
    refine ((L.var (cell i,none)).mul hb).congr (fun _ => rfl) ?_
    rw [show L.D.x = L.y from rfl,ey,show_base]
    simp [ed,derivative,panel,square]
  have u (i) := ht.germ ((hx i).sub (variation (e := e) hq he B i))
    (fun r h => sub_eq_zero.mpr (congrFun (hu r h) i))
  have h₁ := funext fun i => sub_eq_zero.mp (u i).1
  have h₂ := funext fun i => sub_eq_zero.mp (u i).2
  have et : clockAt none L.y = p := by rw [ey,get_clock]
  have ex : readP L.y = x := by rw [ey,get_P]
  change readP L.y = B.position (clockAt none L.y) (c L.y) at h₁
  rw [et,ex,eb,Setup.position,Setup.position] at h₁
  have ec := B.injective _ hp hw (add_left_cancel h₁)
  rw [et,← ec] at h₂
  exact ⟨e,sub_eq_iff_eq_add'.mpr h₂⟩

end Lens
end SwitchingUES.Waves
