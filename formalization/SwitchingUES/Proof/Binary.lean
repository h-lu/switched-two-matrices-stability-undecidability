module

public import SwitchingUES.Proof.Reuse.FiniteLists

/-! Total computability for the reviewed low-bit-first strings and reduced signed fractions. -/
@[expose] public noncomputable section

open FeedbackProof.Eff Computable
namespace SwitchingUES

private def emit (z : ℕ × Bits) : ℕ × Bits :=
  if z.1 = 0 then z else (z.1.div2, z.2 ++ [z.1.bodd])

private theorem digits (t n : ℕ) (b : Bits) (h : n ≤ t) :
    (emit^[t] (n,b)).2 = b ++ n.bits := by
  induction t generalizing b n with
  | zero => obtain rfl : n = 0 := by omega
            simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    by_cases z : n = 0
    · subst n
      simpa [emit] using ih 0 b (by omega)
    have e : n.bits = n.bodd :: n.div2.bits := by
      conv_lhs => rw [← Nat.bit_bodd_div2 n]
      exact Nat.bits_append_bit _ _ fun d => by
        have eq := Nat.bit_bodd_div2 n
        cases u : n.bodd <;> simp [u,d] at eq ⊢
        exact z eq.symm
    simp only [emit, ite_eq_right z]
    rw [ih _ _ (by rw [Nat.div2_val]; omega), e, List.append_assoc]
    rfl

@[fun_prop] theorem compBits : Computable Nat.bits := by
  have he : Computable emit :=
    choose (eq fst (const 0)) Computable.id
      (((Primrec.nat_div2.to_comp).comp fst).pair
        (append snd (cons (Primrec.nat_bodd.to_comp.comp fst) (const []))))
  have h : Computable fun n : ℕ => emit^[n] (n,[]) :=
    recur (a := fun n t => emit^[t] (n,[])) (step := fun z => emit z.2.2)
      Computable.id (Computable.id.pair (const [])) (he.comp (snd.comp snd))
      (fun n k => Function.iterate_succ_apply' _ _ _)
  exact (snd.comp h).of_eq fun n => by simpa using digits n n [] le_rfl

@[fun_prop] theorem compNatBits : Computable natBits := by
  have h : Computable fun n : ℕ => List.replicate n.bits.length true :=
    (FeedbackProof.Eff.map (g := fun _ _ => true) compBits (const true)).of_eq
      fun _ => List.map_const'
  unfold natBits
  fun_prop

private theorem compCoprime :
    ComputablePred fun z : ℕ × ℕ => 0 < z.2 ∧ z.1.Coprime z.2 := by
  have h : ComputablePred fun z : ℕ × ℕ =>
      0 < z.2 ∧ ∀ i < z.2+1, z.1 % i = 0 → z.2 % i = 0 → i = 1 := by
    apply FeedbackProof.Eff.and (by fun_prop)
    exact all_lt (u := fun z : ℕ × ℕ => z.2+1) (r := fun z i => z.1 % i = 0 → z.2 % i = 0 → i = 1)
      (by fun_prop) (by fun_prop)
  refine h.of_eq fun ⟨a,b⟩ => and_congr_right fun hb => ?_
  simp only [← Nat.dvd_iff_mod_eq_zero, Nat.coprime_iff_gcd_eq_one]
  exact ⟨fun f => f _ (Nat.lt_succ_of_le (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)))
      (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),
    fun h i _ hi hj => Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hi hj)⟩

/-- Canonical signed presentation used by both the encoder and the decoder. -/
theorem signedNumerator (q : ℚ) :
    (if q < 0 then -(q.num.natAbs : ℤ) else q.num.natAbs) = q.num := by
  simp only [← Rat.num_neg]
  split <;> omega

def signedValue (s : Bool) (a d : ℕ) : ℚ :=
  (if s then -(a:ℚ) else a) / d

@[fun_prop] theorem compSigned {X : Type} [Primcodable X]
    {s : X → Bool} {a d : X → ℕ} (hs : Computable s) (ha : Computable a) (hd : Computable d) :
    Computable fun x => signedValue (s x) (a x) (d x) := by
  unfold signedValue
  fun_prop

theorem signed_eq (q : ℚ) : signedValue (decide (q < 0)) q.num.natAbs q.den = q := by
  have h := congrArg (Int.cast : ℤ → ℚ) (signedNumerator q)
  push_cast at h
  simp [signedValue, h, Rat.num_div_den]

private theorem canonicalPair : Computable fun q : ℚ => Nat.pair q.num.natAbs q.den := by
  apply solve (p := fun q k => (0 < k.unpair.2 ∧ k.unpair.1.Coprime k.unpair.2) ∧
      signedValue (decide (q < 0)) k.unpair.1 k.unpair.2 = q)
  · exact FeedbackProof.Eff.and (pull compCoprime (unpair.comp snd)) (by fun_prop)
  intro q k
  obtain ⟨a,d,rfl⟩ : ∃ a d, k = Nat.pair a d := ⟨_,_,(Nat.pair_unpair k).symm⟩
  simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨⟨hd,hc⟩,e⟩
    let z : ℤ := if q < 0 then -(a:ℤ) else a
    have hz : z.natAbs = a := by simp [z, apply_ite Int.natAbs]
    have he : (z:ℚ) / ((d:ℤ):ℚ) = q := by simpa [z,signedValue] using e
    have cp : z.natAbs.Coprime (d:ℤ).natAbs := by simpa [hz] using hc
    have h1 := Rat.num_div_eq_of_coprime (by omega) cp
    have h2 := Rat.den_div_eq_of_coprime (by omega) cp
    rw [he] at h1 h2
    rw [h1,hz,show d = q.den by omega]
  · intro e
    have he := congrArg Nat.unpair e
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨⟨q.den_pos,q.reduced⟩,signed_eq q⟩

@[fun_prop] theorem compNumerator : Computable fun q : ℚ => q.num.natAbs :=
  (fst.comp (unpair.comp canonicalPair)).of_eq fun _ => by simp

@[fun_prop] theorem compDenominator : Computable Rat.den :=
  (snd.comp (unpair.comp canonicalPair)).of_eq fun _ => by simp

@[fun_prop] theorem compRatBits : Computable ratBits := by
  have s : Computable fun q : ℚ => decide (q.num < 0) :=
    (show Computable (fun q : ℚ => decide (q < 0)) by fun_prop).of_eq
      fun _ => by simp [Rat.num_neg]
  exact append (append (cons s (const [])) (compNatBits.comp compNumerator))
    (compNatBits.comp compDenominator)

theorem compDyadic : ComputablePred InteriorDyadic := by
  have h : ComputablePred fun q : ℚ => ∃ k < q.den+1, q.den = 2^k :=
    ex_lt (u := fun q : ℚ => q.den+1) (r := fun q k => q.den = 2^k) (by fun_prop) (by fun_prop)
  refine FeedbackProof.Eff.and (qLt (const 0) Computable.id)
    (FeedbackProof.Eff.and (qLt Computable.id (const 1)) (h.of_eq fun q => ?_))
  exact ⟨fun ⟨k,_,e⟩ => ⟨k,e⟩,
    fun ⟨k,e⟩ => ⟨k,by rw [e]; exact Nat.lt_succ_of_lt Nat.lt_two_pow_self,e⟩⟩

end SwitchingUES
