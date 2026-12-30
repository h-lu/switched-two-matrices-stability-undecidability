module

public import SwitchingSupplement.Proof.Projection

/-! Skew rank at most two by an explicit two-column factorization. The parameter enters only through the denominator column and its transpose. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Plane


open Pencils Dynamics Tag
open scoped Classical
variable {p n : ℕ} {I J O : Type} [Fintype I] [Fintype J] [Fintype O]

theorem two_columns {M : Mat n ℝ} (a b : State n)
    (h : ∀ i j, M i j = a i * b j - b i * a j) : M.rank ≤ 2 := by
  let L : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then a i else b i
  let R : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun i j => if i = 0 then b j else -a j
  have e : M = L * R := by
    ext i j
    simp [h,Matrix.mul_apply,L,R,Fin.sum_univ_two,sub_eq_add_neg]
  rw [e]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

variable (S : Detector p I J O) (e : Layout p I O n) (ω : Z (Out p O) → ℚ) (s t : Point p)

def delta : Mat n ℝ := (pair S e ω).eval s 1 - (pair S e ω).eval t 1

theorem skew : (delta S e ω s t).transpose = -(delta S e ω s t) := by
  ext i j
  have h (s : Point p) : 2⁻¹ * ((pair S e ω).eval s 1 i j + (pair S e ω).eval s 1 j i) =
      -(diagonal e i j) := congrArg (fun A : Mat n ℝ => A i j) (symmetric S e ω s 1)
  change (pair S e ω).eval s 1 j i - (pair S e ω).eval t 1 j i =
    -((pair S e ω).eval s 1 i j - (pair S e ω).eval t 1 i j)
  linear_combination 2 * h s - 2 * h t

def gate : Vec (All p I O) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (fun z => if z.2 then Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
       (Sum.elim (fun _ => 0) (fun i => (t i - s i)/2))) z.1 else 0)))

def den (j : All p I O) := S.d₀ (pin j ∘ orig)

theorem at_index (i j : All p I O) :
    delta S e ω s t (e i) (e j) = damped (body S s) ω (1/2) (pin j) i -
      damped (body S t) ω (1/2) (pin j) i :=
  congrArg₂ (· - ·) (value S e ω s i j) (value S e ω t i j)

theorem external (i : Unit ⊕ Unit ⊕ Z (Out p O) × Bool) (j : All p I O) :
    delta S e ω s t (e (.inr i)) (e j) =
    (gate (I := I) s t (.inr i) : ℝ) * den S j - den S (.inr i) * gate s t j := by
  have z : den S (.inr i) = 0 := by
    unfold den
    rw [show pin (Sum.inr i : All p I O) ∘ orig = 0 by ext; simp [pin,orig],S.rat₀.at_zero]
  rw [z,zero_mul,sub_zero,at_index]
  rcases i with _|_|⟨l,_|_⟩
  · exact (sub_self _).trans (zero_mul _).symm
  · exact (sub_self _).trans (zero_mul _).symm
  · exact (sub_self _).trans (zero_mul _).symm
  rcases l with _|_|o|l
  · exact (sub_self _).trans (zero_mul _).symm
  · exact (sub_self _).trans (zero_mul _).symm
  · exact (sub_self _).trans (zero_mul _).symm
  simp only [gate,Sum.elim_inr,ite_true,damped,rotor,row,body,den]
  ring

theorem internal (i j : I) : delta S e ω s t (e (orig i)) (e (orig j)) = 0 := by
  have h (s : Point p) : pull (body S s) (1/2) (pin (orig j)) i = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [pin,orig,g,plane]
  rw [at_index]
  simp only [damped,orig,Sum.elim_inl] 
  rw [show pull (body S s) _ (pin (.inl j)) i = 0 from h s,
      show pull (body S t) _ (pin (.inl j)) i = 0 from h t]
  exact sub_self _

theorem rank : (delta S e ω s t).rank ≤ 2 := by
  apply two_columns (gate s t ∘ e.symm) (den S ∘ e.symm)
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases i with i|i
  · rcases j with j|j
    · refine (internal S e ω s t i j).trans ?_
      simp [gate]
    have h : delta S e ω s t (e (.inl i)) (e (.inr j)) =
        -(delta S e ω s t (e (.inr j)) (e (.inl i))) :=
      congrArg (fun A : Mat n ℝ => A (e (.inr j)) (e (.inl i))) (skew S e ω s t)
    rw [h,external]
    ring
  exact external _ _ _ _ _ _ _

variable {S} {K : Set (Point p)}

theorem realizes (he : S.Exact K) : Realizes (pair S e ω) K :=
  Tag.realize (D := body S) e (fun s _ => ⟨_,_,balanced S s⟩)
    (rep S e ω) (fun _ _ => circuit he)

theorem fixed_projection (he : S.Exact K) (lie : ∀ s ∈ cube p, Generates ((pair S e ω).eval s)) :
    FixedProjection (pair S e ω) := by
  let : NeZero n := ⟨(order e).ne'⟩
  refine ⟨⟨_,(projector e).1,(projector e).2,fun s _ => symmetric S e ω s⟩,
    fun s _ t _ => ⟨skew S e ω s t,rank S e ω s t⟩,fun s hs => ⟨lie _ hs,?_⟩⟩
  have h := Tag.norms (balanced S s) (rep S e ω s) (circuit he)
  rw [units] at h
  exact h

end SwitchingUES.Supplement.Plane
