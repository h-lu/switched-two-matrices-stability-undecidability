module

public import SwitchingUES.Proof.Instance
public import SwitchingSupplement.Proof.Model

/-! Rational rows on tensor powers. Complex evaluation and normalized polynomial interpolation. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical

variable {I : Type} {m n r : ℕ}

abbrev Row (I : Type) := I → ℚ
abbrev Rows (I : Type) (r : ℕ) := Fin r → Row I
abbrev TestRows (I : Type) (m r : ℕ) := Rows (Tuple m I) r

def pureVec (m : ℕ) (x : I → ℂ) (w : Tuple m I) := ∏ j, x (w j)

theorem pure_cons (i : I) (w : Tuple m I) (x : I → ℂ) :
    pureVec (m+1) x (Fin.cons i w) = x i * pureVec m x w := by
  simp [pureVec,Fin.prod_univ_succ]

variable [Fintype I]

def act (a : Row I) (x : Vec I) := ∑ i, (a i : ℝ) * x i

def cAct (a : Row I) (x : I → ℂ) := ∑ i, (a i : ℂ) * x i

theorem form (a : Row I) : Form (act a) := ⟨a,fun _ => rfl⟩

theorem parts (a : Row I) (x : I → ℂ) :
    (cAct a x).re = act a (reVec x) ∧ (cAct a x).im = act a (imVec x) := by
  simp [cAct,act,reVec,imVec]

theorem pure_cx (a : Row (Tuple m I)) (x : Vec I) :
    cAct a (pureVec m (cx x)) = (act a (power m x) : ℂ) := by
  simp [cAct,act,cx,pureVec,power]

def zeroes (W : Rows I r) (x : Vec I) := ∀ i, act (W i) x = 0

def zeroC (W : Rows I r) (x : I → ℂ) := ∀ i, cAct (W i) x = 0

theorem zero_parts (W : Rows I r) (x : I → ℂ) :
    zeroC W x ↔ zeroes W (reVec x) ∧ zeroes W (imVec x) := by
  simp only [zeroC,zeroes,Complex.ext_iff,(parts _ _).1,(parts _ _).2,
    Complex.zero_re,Complex.zero_im,forall_and]

theorem finite (P : Vec I → Prop)
    (sep : ∀ x, (∀ a : Row I, (∀ y, P y → act a y = 0) → act a x = 0) → P x) :
    ∃ r, ∃ W : Rows I r, ∀ x, zeroes W x ↔ P x := by
  obtain ⟨T,ht⟩ := finite_rows P (fun x h => sep x fun a => h _ (form a))
  let e := Fintype.equivFin T.D
  choose a ha using T.rat
  refine ⟨_,fun i => a (e.symm i),fun x => ?_⟩
  rw [← ht]
  exact ⟨fun h i => by rw [ha]; simpa only [Equiv.symm_apply_apply,act] using h (e i),
    fun h i => (ha (e.symm i) x).symm.trans (h _)⟩

theorem read_complex (p : QPoly I) (h : I) :
    ∃ b, ∀ n ≥ b, ∃ a : Row (Tuple n I), ∀ x : I → ℂ, x h = 1 →
      cAct a (pureVec n x) = eval x (ofRat p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun n _ => ⟨fun w => if w = (fun _ => h) then a else 0,fun x hx => ?_⟩⟩
    simp [cAct,ofRat,apply_ite,ite_mul,pureVec,hx]
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,fun n hn => ?_⟩
    obtain ⟨r,er⟩ := ha n (by omega)
    obtain ⟨s,es⟩ := hb n (by omega)
    refine ⟨r+s,fun x hx => ?_⟩
    rw [map_add,map_add,← er x hx,← es x hx]
    simp [cAct,add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+1,fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,er⟩ := ha n (by omega)
      let u (w : Tuple n I) (v : Tuple (n+1) I) := if Fin.cons i w = v then r w else 0
      refine ⟨fun v => ∑ w, u w v,fun x hx => ?_⟩
      rw [map_mul,map_mul,← er x hx]
      have e : eval x (ofRat (X i)) = x i := by simp [ofRat]
      rw [e,cAct,cAct]
      simp only [Rat.cast_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [u,apply_ite, Rat.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true,pure_cons]
      ring

def rowPoly (a : Row (Tuple m I)) : RingOf I := ∑ w, (a w : ℂ) • word w

end SwitchingUES.Supplement.Lift
