module

public import SwitchingUES.Proof.Table
public import SwitchingUES.Proof.Compiler
public import SwitchingUES.Proof.Reuse.ComputableLog

/-!
# Effective strict cuts and the two binary languages
This file proves the logical and encoding steps. Bounds on the growth rate and
the halting-to-UES equivalence are separate mathematical obligations.
-/
@[expose] public noncomputable section
open FeedbackProof FeedbackProof.Eff Computable
open Nat.Partrec (Code)
open Set Filter
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {u v : ℝ}

theorem HasExponent.unique (hu : HasExponent A u) (hv : HasExponent A v) : u = v :=
  tendsto_nhds_unique hu.2.2 hv.2.2

theorem HasExponent.zero_iff (hu : HasExponent A u) : HasExponent A 0 ↔ u = 0 :=
  ⟨hu.unique, fun h => h ▸ hu⟩

theorem HasExponent.nonnegative_iff (hu : HasExponent A u) : Nonnegative A ↔ 0 ≤ u :=
  ⟨fun ⟨_,hv,h⟩ => (hu.unique hv).symm ▸ h, fun h => ⟨_,hu,h⟩⟩

theorem onLine (p : Code × ℕ) : (midpoint p : ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨by exact_mod_cast (legalMidpoint p).1.le, by exact_mod_cast (legalMidpoint p).2.1.le⟩

theorem Line.reduction_of (L : Line) (hd : ∀ s ∈ Icc (0:ℝ) 1, L.dynamics s)
    (he : ∀ p : Code × ℕ, (p.1.eval p.2).Dom ↔ UES (L.pair (midpoint p : ℝ))) :
    L.reduction := by
  refine ⟨cParamBits,L.cListBits,fun p => ⟨legalMidpoint p,he p,?_⟩⟩
  obtain ⟨r,hr,hz,hneg⟩ := (hd _ (onLine p)).1
  rw [hr.zero_iff,hr.nonnegative_iff,he p,hneg,not_lt]
  exact ⟨⟨fun h => le_antisymm hz h,fun h => h.symm.le⟩,Iff.rfl⟩

variable {rate : Input → ℝ}

/-- Totality includes malformed strings. The estimate will only be used on legal inputs. -/
theorem uniform_of_cuts
    (he : ∀ a : Input, HasExponent a.real (rate a) ∧ (UES a.real ↔ rate a < 0))
    (hc : Both (fun _ => True) (fun b => rate (decodeInput b))) :
    UniformComputation := by
  obtain ⟨g,hg,ha⟩ := hc.approx
  have h (p : Bits × ℕ) : ∃ z ∈ g p, |(rat z : ℝ) - rate (decodeInput p.1)| ≤ (2:ℝ)⁻¹ ^ p.2 :=
    ha _ trivial _
  choose q hq hε using h
  refine ⟨_,compRatBits.comp (comp_rat.comp (hg.of_eq_tot hq)),fun a =>
    ⟨_,(he a).1,(he a).2,fun k => ⟨_,rfl,?_⟩⟩⟩
  simpa [one_div] using hε (a.bits,k)

private theorem re_full {Y : Type} [Primcodable Y] {P : Y → Prop}
    (h : Semi (fun _ => True) P) : REPred P := by
  obtain ⟨_,hs,e⟩ := h
  exact hs.of_eq fun y => e y trivial

variable {X : Type} {b : X → Bits} {a : X → Input} {w : Bits → ℝ}

/-- Checking validity first implements the convention for malformed negative instances. -/
private theorem language {P : X → Prop} {R : Bits → Prop}
    (valid : ComputablePred (fun z => ∃ x, b x = z))
    (h : REPred R) (e : ∀ x, R (b x) ↔ P x) :
    REPred (fun z => ∃ x, b x = z ∧ P x) := by
  refine (re_inter valid.to_re h).of_eq fun z => ?_
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,rfl,(e x).mp hx⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨⟨x,rfl⟩,(e x).mpr hx⟩

private theorem complement {P : X → Prop} {R : Bits → Prop}
    (valid : ComputablePred (fun z => ∃ x, b x = z))
    (h : REPred R) (e : ∀ x, R (b x) ↔ ¬ P x) :
    REPred (fun z => ¬ ∃ x, b x = z ∧ P x) := by
  refine (re_union valid.not.to_re h).of_eq fun z => ?_
  constructor
  · rintro (hn|hr) ⟨x,rfl,hx⟩
    · exact hn ⟨x,rfl⟩
    exact (e x).mp hr hx
  · intro hn
    by_cases hz : ∃ x, b x = z
    · obtain ⟨x,rfl⟩ := hz
      exact Or.inr ((e x).mpr fun hx => hn ⟨x,rfl,hx⟩)
    exact Or.inl hz

private theorem coHard (P : X → Prop) (f : Code × ℕ → X) (cf : Computable (b ∘ f))
    (hf : ∀ p : Code × ℕ, (¬(p.1.eval p.2).Dom) ↔ P (f p))
    (S : ℕ → Prop) (hs : REPred fun i => ¬S i) :
    ∃ g : ℕ → X, Computable (b ∘ g) ∧ ∀ i, S i ↔ P (g i) := by
  obtain ⟨c,hc⟩ := ceSource _ hs
  refine ⟨fun i => f (c,i),cf.comp ((const c).pair Computable.id),fun i => ?_⟩
  simpa only [← hc i, not_not] using hf (c,i)

private theorem classify
    (valid : ComputablePred (fun z => ∃ x, b x = z))
    (hw : Both (fun _ => True) w)
    (he : ∀ x, HasExponent (a x).real (w (b x)) ∧ (UES (a x).real ↔ w (b x) < 0))
    (f : Code × ℕ → X) (cf : Computable (b ∘ f))
    (hf : ∀ p : Code × ℕ, ((p.1.eval p.2).Dom ↔ UES (a (f p)).real) ∧
      (¬(p.1.eval p.2).Dom ↔ HasExponent (a (f p)).real 0) ∧
      (¬(p.1.eval p.2).Dom ↔ Nonnegative (a (f p)).real)) :
    Classification b a := by
  have neg : REPred fun z => w z < 0 := by
    simpa using re_full (hw.2.atQ Computable.id (fun _ _ => trivial) (const 0))
  have pos : REPred fun z => 0 < w z := by
    simpa using re_full (hw.1.atQ Computable.id (fun _ _ => trivial) (const 0))
  refine ⟨⟨language valid neg (fun x => (he x).2.symm),?_⟩,
    ⟨complement valid (re_union neg pos) ?_,coHard (fun x => HasExponent (a x).real 0) f cf (fun p => (hf p).2.1)⟩,
    ⟨complement valid neg ?_,coHard (fun x => Nonnegative (a x).real) f cf (fun p => (hf p).2.2)⟩⟩
  · intro S hs
    obtain ⟨c,hc⟩ := ceSource S hs
    exact ⟨fun i => f (c,i),cf.comp ((const c).pair Computable.id),
      fun i => (hc i).trans (hf (c,i)).1⟩
  · intro x
    rw [(he x).1.zero_iff]
    exact ne_iff_lt_or_gt.symm
  · intro x
    rw [(he x).1.nonnegative_iff,not_le]

theorem classify_all (L : Line) (hl : L.reduction)
    (he : ∀ a : Input, HasExponent a.real (rate a) ∧ (UES a.real ↔ rate a < 0))
    (hc : Both (fun _ => True) (fun b => rate (decodeInput b))) :
    Classification Input.bits id := by
  refine classify validInput hc (fun a => by simpa using he a)
    (fun p => L.input (midpoint p)) hl.2.1 ?_
  intro p
  simpa only [id_eq,realization] using! (hl.2.2 p).2

theorem classify_line (L : Line) (hl : L.reduction)
    (he : ∀ a : Input, HasExponent a.real (rate a) ∧ (UES a.real ↔ rate a < 0))
    (hc : Both (fun _ => True) (fun b => rate (decodeInput b))) :
    Classification (fun q : {q : ℚ // InteriorDyadic q} => ratBits q.val)
      (fun q => L.input q.val) := by
  have c := hc.comp (R := fun _ => True) (L.cBits.comp (fst.comp compReadQ))
    (fun _ _ => trivial)
  refine classify validDyadic c ?_ (fun p => ⟨midpoint p,legalMidpoint p⟩) hl.1 ?_
  · rintro ⟨q,hq⟩
    have h : readQ (ratBits q) = (q,[]) := by simpa using read_q q []
    simpa [h] using he (L.input q)
  · intro p
    simpa only [realization] using! (hl.2.2 p).2

end SwitchingUES
