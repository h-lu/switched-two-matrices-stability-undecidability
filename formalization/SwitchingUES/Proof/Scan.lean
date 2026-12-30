module

public import SwitchingUES.Proof.Displays

/-! The designated slab midpoint separates the two branches strictly at every scan. No decision about a general real parameter is used. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


def point (e : ℕ) : ℝ := 5 / 2^(e+3)

theorem point_eq (p : Code × ℕ) :
    (midpoint p : ℝ) = point (boxProgram p).encodeCode := by simp [midpoint,point]

def Scan (u : Prog) (j : ℕ) (w : Work) : Prop :=
  (∃ h, w.tag = stamp (none : Ctrl u) h) ∧
  (∃ t, w.data = pack (inputTape j) t) ∧
  ∃ y : I, w.x.val = (prepare y).val / 2^j

theorem scan_zero (u : Prog) (w : Work) : Scan u 0 (start u w) :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩,w.x,by simp [start]⟩

variable {u : Prog} {e j : ℕ} {w z : Work}

theorem Scan.test (h : Scan u j w) {e : ℕ} (hj : j ≤ e) :
    (j < e → point e < (halve w.x).val) ∧ (j = e → (halve w.x).val < point e) := by
  obtain ⟨_,_,y,hy⟩ := h
  change (j < e → point e < w.x.val / 2) ∧ (j = e → w.x.val / 2 < point e)
  rw [hy,div_right_comm]
  constructor
  · intro lt
    have he : point e ≤ point (j+1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right lt 3))
    apply lt_of_le_of_lt he
    change 5 / (2:ℝ)^(j+1+3) < (7 + y.val) / 8 / 2 / 2^j
    rw [Nat.add_assoc, pow_add, mul_comm ((2:ℝ)^j), ← div_div]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [y.property.1]
  · rintro rfl
    change (7 + y.val) / 8 / 2 / 2^j < 5 / (2:ℝ)^(j+3)
    rw [pow_add, mul_comm ((2:ℝ)^j), ← div_div]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [y.property.2]

theorem input_update (j : ℕ) :
    inputTape (j+1) = Function.update (inputTape j) K'.main (Γ'.bit0 :: inputTape j .main) := by
  funext k
  cases k <;> simp [inputTape, K'.elim, -trList]
  exact input_succ j

theorem Scan.next (h : Scan u j w) (hj : j ≤ e) (hz : step u (point e) w z) :
    (j < e ∧ Scan u (j+1) z) ∨ (j = e ∧ Displays u (init u [2^e]) z) := by
  have ht := h.test hj
  obtain ⟨⟨b,hb⟩,⟨t,hd⟩,y,hy⟩ := h
  obtain ⟨r,a,hr,ha,hen,hx,hex⟩ := hz
  have hsrc := (stamp_eq.mp (hb.symm.trans hr)).1
  rw [hd] at hex
  match r with
  | some (some _) => contradiction
  | none =>
    have lt := lt_of_le_of_ne hj (fun eq => (ht.2 eq).not_ge hen)
    obtain ⟨v,hop,he⟩ := hex
    refine .inl ⟨lt, ⟨_,ha⟩, ⟨t, ?_⟩, y, ?_⟩
    · rw [input_update]
      exact (Eq.trans he ((push_spec _ _ _ _ _).1 hop))
    · change z.x = halve w.x at hx
      rw [hx, pow_succ, ← div_div]
      exact congrArg (· / 2) hy
  | some none =>
    have eq := hj.eq_or_lt.resolve_right (fun lt => (ht.1 lt).not_ge hen)
    subst e
    have hi : trNormal u .halt ∈ support u := (initial u).property
    refine .inr ⟨rfl, Finset.some_mem_insertNone.mpr hi, stamp (α := Rule u) (some none) a,
      t, ?_, hex⟩
    rw [ha]
    simp [dest,init,configCode,tagged,restrictLabel,hi,initial]

theorem Scan.advance (h : Scan u j w) (hj : j ≤ e) : ∃ z, step u (point e) w z := by
  have ht := h.test hj
  obtain ⟨⟨b,hb⟩,⟨t,hd⟩,y,hy⟩ := h
  rcases hj.eq_or_lt with rfl | lt
  · let r : Rule u := some none
    exact ⟨⟨stamp (dest r) (stamp r b),w.x,w.data⟩,r,b,hb,rfl,(ht.2 rfl).le,rfl,rfl⟩
  · let r : Rule u := none
    exact ⟨⟨stamp (dest r) (stamp r b),halve w.x,pack (inputTape (j+1)) t⟩,
      r,b,hb,rfl,(ht.1 lt).le,rfl,pack (inputTape (j+1)) t,
      (by rw [hd]; exact (push_spec _ _ _ _ _).2 (congrArg (fun l => pack l t) (input_update _))),rfl⟩

end SwitchingUES.Registers
