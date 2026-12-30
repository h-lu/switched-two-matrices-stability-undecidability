module

public import SwitchingUES.Proof.RationalGrid

/-! Uniform algorithms for the rational certificates, with no fixed input dimensions. -/
@[expose] public noncomputable section

open FeedbackProof.Eff Computable

namespace SwitchingUES
variable {X : Type} [Primcodable X] {n m i j : X → ℕ} {u : X → ℚ}
    {U V : X → Rows} {r : X → Raw}

@[fun_prop] theorem cTol (hm : Computable m) (hn : Computable n) (hi : Computable i) :
    Computable fun x => tol (m x) (n x) (i x) := by
  unfold tol
  fun_prop

namespace Tables

@[fun_prop] theorem cEntry (hu : Computable U) (hi : Computable i) (hj : Computable j) :
    Computable fun x => entry (U x) (i x) (j x) := by
  unfold entry
  fun_prop

theorem cMake (hn : Computable n) {g : X → ℕ → ℕ → ℚ}
    (c : Computable fun z : (X × ℕ) × ℕ => g z.1.1 z.1.2 z.2) :
    Computable fun x => make (n x) (g x) :=
  table hn (g := fun x i => tab (n x) (g x i))
    (table (X := X × ℕ) (Y := ℚ) (u := fun z => n z.1) (hn.comp fst)
      (g := fun z => g z.1 z.2) c)

@[fun_prop] theorem cUnit (hn : Computable n) : Computable fun x => unit (n x) :=
  cMake hn (g := fun _ i j => if i = j then 1 else 0) (by fun_prop)

@[fun_prop] theorem cFactor (hn : Computable n) (h : Computable u) (hu : Computable U) :
    Computable fun x => factor (n x) (u x) (U x) :=
  cMake hn (g := fun x i j => (if i = j then 1 else 0) + u x * entry (U x) i j)
    (by fun_prop)

@[fun_prop] theorem cMul (hn : Computable n) (hu : Computable U) (hv : Computable V) :
    Computable fun x => mul (n x) (U x) (V x) := by
  refine cMake hn (g := fun x i j => ∑ k ∈ Finset.range (n x),
    entry (U x) i k * entry (V x) k j) ?_
  exact sumQ (X := (X × ℕ) × ℕ) (u := fun z => n z.1.1)
    (s := fun z k => entry (U z.1.1) z.1.2 k * entry (V z.1.1) k z.2)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem cMass (hn : Computable n) (hu : Computable U) :
    Computable fun x => mass (n x) (U x) :=
  sumQ hn (s := fun x i => ∑ j ∈ Finset.range (n x), |entry (U x) i j|)
    (sumQ (X := X × ℕ) (u := fun z => n z.1) (s := fun z j => |entry (U z.1) z.2 j|)
      (hn.comp fst) (by fun_prop))

@[fun_prop] theorem cTr (hn : Computable n) (hu : Computable U) :
    Computable fun x => tr (n x) (U x) :=
  sumQ hn (s := fun x i => entry (U x) i i) (by fun_prop)

@[fun_prop] theorem cRadius : Computable radius :=
  compNumerator.comp (sumQ (X := Raw) (s := fun r i =>
    mass r.2.1 ((r.2.2[i]?).getD [])) fst (by fun_prop))

theorem cExtend {l : X → List Rows} (hr : Computable r) (hq : Computable u)
    (hl : Computable l) : Computable fun x => extend (r x) (u x) (l x) := by
  refine flatMap (snd.comp (snd.comp hr)) (g := fun x W => (l x).map fun T =>
    mul (r x).2.1 (factor (r x).2.1 (u x) W) T) ?_
  exact FeedbackProof.Eff.map (X := X × Rows) (Z := Rows) (Y := Rows)
    (l := fun z => l z.1) (g := fun z T =>
      mul (r z.1).2.1 (factor (r z.1).2.1 (u z.1) z.2) T)
    (hl.comp fst) (by fun_prop)

@[fun_prop] theorem cProducts (hr : Computable r) (hq : Computable u) (hn : Computable n) :
    Computable fun x => products (r x) (u x) (n x) :=
  recur (a := fun x i => products (r x) (u x) i)
    (step := fun z => extend (r z.1) (u z.1) z.2.2) hn
    (cons (cUnit (fst.comp (snd.comp hr))) (const []))
    (cExtend (hr.comp fst) (hq.comp fst) (snd.comp snd)) (fun _ _ => rfl)

end Tables
end SwitchingUES
