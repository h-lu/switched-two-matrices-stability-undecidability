module

public import SwitchingUES.Proof.RealMachine

/-! Exact simulation at each real execution step, with arbitrary contents under the fresh markers. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


def Displays (u : Prog) (c : Config) (w : Work) : Prop :=
  c.l ∈ (support u).insertNone ∧
  ∃ h t, w.tag = stamp (tagged u (configCode c)) h ∧ w.data = pack c.stk t

variable {u : Prog} {c c' : Config} {w z : Work} {s : ℝ}

theorem Displays.next (hw : Displays u c w) (hz : step u s w z) :
    ∃ v, TM2.step tr c = some v ∧ Displays u v z := by
  let _ : Inhabited Λ' := ⟨trNormal u .halt⟩
  obtain ⟨hc,h,t,ht,hd⟩ := hw
  obtain ⟨r,b,hr,hb,_,_,he⟩ := hz
  have hsrc := (stamp_eq.mp (ht.symm.trans hr)).1
  match r with
  | none => contradiction
  | some none => contradiction
  | some (some ⟨⟨q,a⟩,⟨br,hbr⟩⟩) =>
    obtain ⟨l,v,S⟩ := c
    change some (restrictLabel u l,v) = some (some q,a) at hsrc
    obtain ⟨hl,rfl⟩ := Prod.mk.inj (Option.some.inj hsrc)
    match l with
    | none => contradiction
    | some i =>
      have hi := Finset.some_mem_insertNone.mp hc
      have hq : (⟨i,hi⟩ : Label u) = q := by
        simpa [restrictLabel,hi] using hl
      subst q
      let c' := TM2.stepAux (tr i) v S
      have htm : TM2.step tr ⟨some i,v,S⟩ = some c' := rfl
      refine ⟨c', htm, TM2.step_supports tr (tr_supports u .halt) htm hc,
        stamp (α := Rule u) (some (some ⟨⟨⟨i,hi⟩,v⟩,⟨br,hbr⟩⟩)) b, t, ?_⟩
      change Exec br.ops w.data z.data at he
      rw [hd] at he
      have spec := (traces_spec (tr i) v S t z.data br.out).1 ⟨br,hbr,he,rfl⟩
      refine ⟨?_,spec.1⟩
      rw [show configCode c' = br.out from spec.2]
      exact hb

theorem Displays.advance (s : ℝ) (hw : Displays u c w) (he : TM2.step tr c = some c') :
    ∃ z, step u s w z ∧ Displays u c' z := by
  let _ : Inhabited Λ' := ⟨trNormal u .halt⟩
  obtain ⟨hc,h,t,ht,hd⟩ := hw
  have hdest := TM2.step_supports tr (tr_supports u .halt) he hc
  obtain ⟨l,v,S⟩ := c
  match l with
  | none => contradiction
  | some i =>
    have hi := Finset.some_mem_insertNone.mp hc
    have heq : c' = TM2.stepAux (tr i) v S := (Option.some.inj he).symm
    obtain ⟨br,hbr,hop,hout⟩ :=
      (traces_spec (tr i) v S t (pack c'.stk t) (configCode c')).2 (by rw [heq]; exact ⟨rfl,rfl⟩)
    let q : Label u := ⟨i,hi⟩
    let r : Rule u := some (some ⟨⟨q,v⟩,⟨br,hbr⟩⟩)
    refine ⟨⟨stamp (dest r) (stamp r h),w.x,pack c'.stk t⟩,
      ⟨r,h,?_,rfl,trivial,rfl,?_⟩, hdest, stamp r h, t, ?_, rfl⟩
    · rw [ht]
      simp [configCode, tagged, restrictLabel, hi, source, r, q]
    · rw [hd]
      exact hop
    · rw [← hout]
      rfl

end SwitchingUES.Registers
