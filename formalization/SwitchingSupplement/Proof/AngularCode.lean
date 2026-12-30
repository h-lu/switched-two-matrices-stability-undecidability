module

public import SwitchingSupplement.Proof.ComplexBlocks
public import SwitchingSupplement.Proof.MasterGraph

/-! A rational syntax for the angular derivative and its action on a polynomial clock. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Harmonic


open Waves QE FeedbackProof FeedbackProof.Eff Computable

def bit (i : ℕ) := decide (i ≠ 0)
def decode (p : RP) : Ang := interp (MvPolynomial.C) (fun i => MvPolynomial.X (bit i)) p

@[simp] theorem literal (q : ℚ) : decode (lit q) = MvPolynomial.C q := interp_lit .. 
@[simp] theorem variable_ (i : ℕ) : decode (vr i) = MvPolynomial.X (bit i) := interp_vr ..
@[simp] theorem add (p q : RP) : decode (plus p q) = decode p + decode q := interp_plus ..
@[simp] theorem mul (p q : RP) : decode (times p q) = decode p * decode q := interp_times ..
@[simp] theorem neg (p : RP) : decode (opp p) = -decode p := by simp [opp]
@[simp] theorem pow (p : RP) (k : ℕ) : decode (power p k) = decode p ^ k := interp_power ..

def change (i : ℕ) : RP := if i = 0 then opp (vr 1) else vr 0

def step (i : ℕ) (t : RP × RP) : RP × RP :=
  (times (vr i) t.1,plus (times (change i) t.1) (times (vr i) t.2))

def jet (l : List ℕ) := l.foldr step (lit 1,lit 0)

def diff (F : RP) : RP := F.flatMap fun w => times (lit w.1) (jet w.2).2

open MvPolynomial

theorem d_prod (p q : Ang) : angular (p*q) = angular p * q + p * angular q := by
  unfold angular; rw [pderiv_mul,pderiv_mul]; ring

theorem d_add (p q : Ang) : angular (p+q) = angular p + angular q := by
  unfold angular; rw [map_add,map_add]; ring

@[simp] theorem d_const (q : ℚ) : angular (C q) = 0 := by simp [angular]

theorem d_x (i : ℕ) : angular (X (bit i)) = decode (change i) := by
  by_cases e : i = 0 <;> simp [angular,change,bit,e]

theorem jet_spec (l : List ℕ) :
    decode (jet l).1 = (l.map (fun i => X (bit i) : ℕ → Ang)).prod ∧
    angular (decode (jet l).1) = decode (jet l).2 := by
  induction l with
  | nil => simp [jet,angular]
  | cons i l ih =>
    rw [show jet (i::l) = step i (jet l) from rfl]
    simp only [step,mul,add,variable_,List.map_cons,List.prod_cons,d_prod,d_x,ih.2]
    simp [ih.1]

theorem diff_spec (p : RP) : decode (diff p) = angular (decode p) := by
  induction p with
  | nil => simp [diff,decode,angular]
  | cons a p ih =>
    have e : decode (a::p) = C a.1 * decode (jet a.2).1 + decode p := by
      rw [(jet_spec _).1]; exact interp_cons _ _ _ _
    rw [e,d_add,d_prod,d_const,zero_mul,zero_add,(jet_spec _).2,← ih]
    exact (add (times (lit a.1) (jet a.2).2) (diff p)).trans
      (by rw [mul,literal])

theorem cChange : Computable change := Eff.choose (Eff.eq Computable.id (const 0))
  (const _) (const _)

theorem cStep : Computable₂ step :=
  ((cTimes (cVr fst) (fst.comp snd)).pair
    (cPlus (cTimes (cChange.comp fst) (fst.comp snd))
      (cTimes (cVr fst) (snd.comp snd)))).to₂

theorem cJet : Computable jet :=
  Eff.foldr Computable.id (const _) (g := fun _ => step)
    (cStep.comp (fst.comp snd) (snd.comp snd))

theorem cDiff : Computable diff :=
  Eff.flatMap (Computable.id (α := RP)) (g := fun _ (w : ℚ × List ℕ) => times (lit w.1) (jet w.2).2)
    (cTimes (cLit (fst.comp snd)) (snd.comp (cJet.comp (snd.comp snd))))

end SwitchingUES.Supplement.Harmonic
