module

public import SwitchingUES.Proof.Factor

/-! A nonzero invariant moment supplies a nonzero pure moment in the preceding grade. This rules out residual tensors even for inputs with no projective solutions. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


variable {A : Ideal (RingOf I)} {h : I} {σ : I → ℂ} {L : Moment I}

def Pure (h : I) (x : I → ℂ) (L : Moment I) :=
  ∀ i, slice L i = x i • slice L h

theorem Even.odd_constant (le : Even σ L) (hf : σ h = 1) {i : I} (hi : σ i = -1)
    (n : ℕ) : Tensors.slice L i (X h ^ n) = 0 := by
  have u := le _ (Fin.cons (α := fun _ => I) i (fun _ : Fin n => h))
  rw [parity_cons,hi,show parity σ (fun _ : Fin n => h) = 1 by simp [parity,hf],
    mul_one,word_cons,const_word,neg_one_mul] at u
  exact neg_eq_self.mp u

theorem Live.principal (l : Live A (n+2) L) (le : Even σ L) (hn : L ≠ 0)
    (g : Good A h σ n) (hf : σ h = 1) (hs : ∀ i, σ i * σ i = 1) :
    (∀ i, σ i = -1 → slice L i = 0) ∨
    ∃ j r, σ j = -1 ∧ (r : ℂ) ≠ 0 ∧
      slice (slice L j) j = (r ^ 2) • slice (slice L h) h := by
  by_cases he : ∀ i, σ i = -1 → slice L i = 0
  · exact .inl he
  right
  push Not at he
  obtain ⟨i,hi,hn'⟩ := he
  obtain ⟨j,hj,hij⟩ := le.odd l.grade hi hs hn'
  have ne := (l.cut h).nonzero (g.next hf) (l.nonzero ((g.next hf).next hf) hn)
  have prop (u) (hu : σ u = -1) := g.prop ((l.cut j).cut u) (le.pair hj hu)
    ((l.cut h).cut h) ((le.slice hf).slice hf) ne
  obtain ⟨a,ha⟩ := prop j hj
  obtain ⟨b,hb⟩ := prop i hi
  rw [slice_comm] at hij
  have ha' : a ≠ 0 := by
    intro hz
    have he := l.exchange g hf ha hb
    rw [hz,zero_smul] at he
    rcases smul_eq_zero.mp he.symm with h | h
    · exact hij (hb.trans (by rw [h,zero_smul]))
    · exact hij (by rw [h,slice_zero])
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < 2 by decide)
  exact ⟨j,r,hj,fun e => ha' (by simp [← hr,e]),by rw [hr,ha]⟩

theorem Good.pure (g : Good A h σ n) (hf : σ h = 1) (hs : ∀ i, σ i * σ i = 1)
    (l : Live A (n+2) L) (le : Even σ L) (hn : L ≠ 0) :
    ∃ (M : Moment I) (x : I → ℂ), Live A (n+1) M ∧ Pure h x M ∧ M (X h ^ (n+1)) ≠ 0 := by
  have nz := l.nonzero ((g.next hf).next hf) hn
  have nz' := (l.cut h).nonzero (g.next hf) nz
  have ne : slice L h (X h ^ (n+1)) ≠ 0 :=
    fun e => nz ((g.next hf).sep _ (l.cut h).grade (l.cut h).kill (le.slice hf) e)
  have ep (i) (hi : σ i = 1) := (g.next hf).prop (l.cut i) (le.slice hi)
    (l.cut h) (le.slice hf) nz
  have split (i) : σ i = 1 ∨ σ i = -1 := sq_eq_one_iff.mp (by rw [sq,hs])
  rcases l.principal le hn g hf hs with hz | ⟨j,r,hj,hr,e⟩
  · have prop (i) : ∃ a : ℂ, slice L i = a • slice L h := by
      rcases split i with hi | hi
      · exact ep _ hi
      exact ⟨0,by rw [hz _ hi,zero_smul]⟩
    choose x hx using prop
    exact ⟨_,x,l.cut h,fun i => by rw [slice_comm,hx i,slice_smul],ne⟩
  let M := r • slice L h + slice L j
  have prop (i) : ∃ a : ℂ, slice M i = a • slice M h := by
    rcases split i with hi | hi
    · obtain ⟨a,ha⟩ := ep _ hi
      use a
      unfold M
      simp only [slice_add,slice_smul]
      rw [slice_comm L h i,slice_comm L j i,ha,slice_smul,slice_smul,
        slice_comm L j h,smul_add,smul_comm r a]
    obtain ⟨b,hb⟩ := g.prop ((l.cut j).cut i) (le.pair hj hi)
      ((l.cut h).cut h) ((le.slice hf).slice hf) nz'
    let c := (r ^ 2)⁻¹ * b
    have ec : slice L i = c • slice L j := by
      rw [show c = (r ^ 2)⁻¹ * b from rfl,mul_smul,← l.exchange g hf e hb,
        inv_smul_smul₀ (pow_ne_zero _ hr)]
    use c*r
    simp only [M,slice_add,slice_smul]
    rw [slice_comm L h i,slice_comm L j i,ec,slice_smul,slice_smul,e]
    rw [mul_smul c r,smul_add r,smul_smul r r,← sq,smul_add c,add_comm,smul_comm r c]
  choose x hx using prop
  refine ⟨M,x,((l.cut h).scale r).add (l.cut j),hx,?_⟩
  simp only [M,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    le.odd_constant hf hj,add_zero]
  exact mul_ne_zero hr ne

end SwitchingUES.Tensors
