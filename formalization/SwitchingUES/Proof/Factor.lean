module

public import SwitchingUES.Proof.Separation

/-! At a fixed high grade invariant moments are proportional. Factor their odd slices to obtain a genuine character one grade lower. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


variable {A : Ideal (RingOf I)} {h : I} {σ : I → ℂ} {L M : Moment I}

structure Live (A : Ideal (RingOf I)) (n : ℕ) (L : Moment I) : Prop where
  grade : Grade n L
  kill : Kills A L

theorem Live.scale (e : Live A n L) (c : ℂ) : Live A n (c • L) :=
  ⟨fun hk w => by simp [e.grade hk w], fun p hp => by simp [e.kill p hp]⟩

theorem Live.sub (e : Live A n L) (f : Live A n M) : Live A n (L - M) :=
  ⟨fun hk w => by simp [e.grade hk w, f.grade hk w],
    fun p hp => by simp [e.kill p hp,f.kill p hp]⟩

theorem Live.add (e : Live A n L) (f : Live A n M) : Live A n (L + M) :=
  ⟨fun hk w => by simp [e.grade hk w, f.grade hk w],
    fun p hp => by simp [e.kill p hp,f.kill p hp]⟩

theorem Live.cut (e : Live A (n+1) L) (i : I) : Live A n (slice L i) :=
  ⟨Grade.slice e.grade i,e.kill.slice i⟩

theorem Even.scale (e : Even σ L) (c : ℂ) : Even σ (c • L) := by
  intro k w
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_left_comm (parity _ _),e k w]

theorem Even.sub (e : Even σ L) (f : Even σ M) : Even σ (L-M) := by
  intro k w
  simp only [LinearMap.sub_apply,mul_sub,e k w,f k w]

@[simp] theorem slice_smul (c : ℂ) (L : Moment I) (i : I) :
    slice (c • L) i = c • slice L i := rfl
@[simp] theorem slice_sub (L M : Moment I) (i : I) :
    slice (L-M) i = slice L i - slice M i := rfl
@[simp] theorem slice_add (L M : Moment I) (i : I) :
    slice (L+M) i = slice L i + slice M i := rfl
@[simp] theorem slice_zero (i : I) : slice (0 : Moment I) i = 0 := rfl

theorem Good.prop (g : Good A h σ n) (l : Live A n L) (le : Even σ L)
    (m : Live A n M) (me : Even σ M) (hn : M ≠ 0) : ∃ a : ℂ, L = a • M := by
  have hz : M (X h^n) ≠ 0 := fun e => hn (g.sep M m.grade m.kill me e)
  let a := L (X h^n) / M (X h^n)
  have e := l.sub (m.scale a)
  refine ⟨a,sub_eq_zero.mp (g.sep _ e.grade e.kill (le.sub (me.scale a)) ?_)⟩
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,a,div_mul_cancel₀ _ hz,sub_self]

theorem Live.nonzero (l : Live A n L) (g : Good A h σ n) (hne : L ≠ 0) :
    slice L h ≠ 0 := fun e => hne (g.inj L l.grade l.kill e)

theorem parity_cons (σ : I → ℂ) (i : I) (w : Fin n → I) :
    parity σ (Fin.cons i w) = σ i * parity σ w := by
  simp [parity,Fin.prod_univ_succ]

theorem Even.pair (le : Even σ L) {i j : I} (hi : σ i = -1) (hj : σ j = -1) :
    Even σ (Tensors.slice (Tensors.slice L i) j) := by
  intro n w
  have e := le _ (Fin.cons (α := fun _ => I) i (Fin.cons j w))
  rw [parity_cons,parity_cons,hi,hj,← mul_assoc,neg_one_mul,neg_neg,one_mul,
    word_cons,word_cons] at e
  exact e

theorem Even.odd (le : Even σ L) (hg : Grade (n+1) L) {i : I} (hi : σ i = -1)
    (hs : ∀ j, σ j * σ j = 1) (hn : Tensors.slice L i ≠ 0) :
    ∃ j, σ j = -1 ∧ Tensors.slice (Tensors.slice L i) j ≠ 0 := by
  by_contra! hf
  apply hn
  apply Grade.zero (hg.slice i)
  intro w
  by_cases e : ∀ j, σ (w j) = 1
  · have u := le _ (Fin.cons (α := fun _ => I) i w)
    rw [parity_cons,hi,show parity σ w = 1 by simp [parity,e],mul_one,word_cons,neg_one_mul] at u
    exact neg_eq_self.mp u
  push Not at e
  obtain ⟨j,hj⟩ := e
  have ej := (sq_eq_one_iff.mp (show σ (w j) ^ 2 = 1 by rw [sq,hs])).resolve_left hj
  obtain ⟨p,hp⟩ := Finset.dvd_prod_of_mem (fun k => (X (w k) : RingOf I)) (Finset.mem_univ j)
  rw [word,hp,← slice_apply,hf _ ej]
  rfl

/-- Commuting the three contractions removes the ambiguity of the odd slices. -/
theorem Live.exchange (l : Live A (n+2) L) (g : Good A h σ n) (hf : σ h = 1)
    {i j : I} {a b : ℂ} (ha : slice (slice L j) j = a • slice (slice L h) h)
    (hb : slice (slice L j) i = b • slice (slice L h) h) :
    a • slice L i = b • slice L j := by
  have e := ((l.cut i).scale a).sub ((l.cut j).scale b)
  have f := e.cut h
  apply sub_eq_zero.mp
  apply (g.next hf).inj _ e.grade e.kill
  apply g.inj _ f.grade f.kill
  have he : slice (slice (slice L j) j) i = slice (slice (slice L j) i) j :=
    slice_comm _ _ _
  rw [ha,hb,slice_smul,slice_smul] at he
  rw [slice_sub,slice_sub,slice_smul,slice_smul,slice_smul,slice_smul]
  rw [slice_comm L i,slice_comm L j,slice_comm (slice L h) i,slice_comm (slice L h) j,he,sub_self]

end SwitchingUES.Tensors
