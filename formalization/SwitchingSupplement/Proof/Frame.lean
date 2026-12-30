module

public import SwitchingSupplement.Proof.Net
public import SwitchingSupplement.Proof.Clamp

/-! Signed rational centers and coordinate directions give a quotient map with an explicit rational right inverse. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Positive


open Pencils PolyLyap
open scoped Classical

def RatEntries {ι κ : Type} (M : Matrix ι κ ℝ) :=
  ∀ i j, ∃ q : ℚ, M i j = (q:ℝ)

abbrev Node (n : ℕ) (L : Type) := (Fin n ⊕ L) × Bool

variable {n : ℕ} {L : Type} (k : Fin n) (δ : ℚ) (q : L → RationalPoint n)

def side (i : Fin n ⊕ L) : State n :=
  Sum.elim (fun l => (δ:ℝ) • pin l) (fun a => toReal (q a)) i

def point (z : Node n L) : State n := if z.2 then side δ q z.1 else -side δ q z.1

def proj : Matrix (Fin n) (Node n L) ℝ :=
  Matrix.of fun i j => if i = k then 1 else point δ q j i

def plus (i : Fin n) : Node n L := (.inl i,true)

def sectionM (k : Fin n) (δ : ℚ) : Matrix (Node n L) (Fin n) ℝ :=
  Matrix.of fun i j => if j = k then pin (plus k) i
    else (δ:ℝ)⁻¹ * (pin (plus j) i - pin (plus k) i)

theorem proj_row (j : Node n L) : proj k δ q k j = 1 := by simp [proj]

theorem rat_proj : RatEntries (proj k δ q) := by
  intro i j
  have e : ∃ a : ℚ, side δ q j.1 i = (a:ℝ) := by
    rcases j with ⟨l|u,b⟩
    · exact ⟨if i = l then δ else 0,by simp [side,pin,mul_ite]; split_ifs <;> simp⟩
    exact ⟨q u i,rfl⟩
  obtain ⟨a,u⟩ := e
  exact ⟨if i = k then 1 else if j.2 then a else -a,by simp [proj,point,ite_apply,u]; split_ifs <;> simp⟩

theorem rat_section : RatEntries (sectionM (L := L) k δ) := by
  intro i j
  let w (l : Fin n) : ℚ := if i = plus l then 1 else 0
  exact ⟨if j = k then w k else δ⁻¹ * (w j - w k),by simp [sectionM,pin,w]; split_ifs <;> simp⟩

theorem proj_pin [Fintype L] (j : Node n L) (i : Fin n) :
    ∑ l, proj k δ q i l * pin j l = proj k δ q i j :=
  Tag.dot_pin j (proj k δ q i)

theorem right_inverse [Fintype L] (d : 0 < (δ:ℝ)) :
    proj k δ q * sectionM (L := L) k δ = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases a : j = k
  · subst j
    simp only [sectionM,Matrix.of_apply,ite_true,proj_pin]
    simp [proj,point,plus,side,pin]; split_ifs <;> rfl
  have u : ∑ l, proj k δ q i l * sectionM (L := L) k δ l j =
      (δ:ℝ)⁻¹ * (proj k δ q i (plus j) - proj k δ q i (plus k)) := by
    simp only [sectionM,Matrix.of_apply,ite_eq_right a,mul_left_comm _ (δ:ℝ)⁻¹,← Finset.mul_sum,
      mul_sub,Finset.sum_sub_distrib,proj_pin]
  rw [u]
  by_cases e : i = k
  · subst i; simp [proj_row,Ne.symm a]
  by_cases b : i = j
  · subst i
    simp [proj,a,point,plus,side,pin,d.ne']
  simp [proj,e,b,point,plus,side,pin]

theorem point_ball [NeZero n] {g : Gauge n}
    (u : ∀ i, g.val ((δ:ℝ) • pin i) ≤ 1) (v : ∀ l, g.val (toReal (q l)) ≤ 1)
    (j : Node n L) : g.val (point δ q j) ≤ 1 := by
  have a : g.val (side δ q j.1) ≤ 1 := by
    rcases j with ⟨i|l,_⟩
    · exact u i
    exact v l
  rw [point]
  split
  · exact a
  rw [← neg_one_smul ℝ,g.scale]
  simpa using a

end SwitchingUES.Supplement.Positive
