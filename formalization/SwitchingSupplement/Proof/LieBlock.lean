module

public import SwitchingSupplement.Proof.LieSplit

/-! The constant first generator as the block diagonal drift and a sum of individual couplings. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Tag


attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

open Pencils Dynamics
variable {I O : Type} [Fintype I] [Fintype O]

def drift (S : Body I O) : Sq (Full I O) :=
  Matrix.of fun i => Sum.elim (fun l => (embed (initial S l) : Vec (Full I O)))
    (Sum.elim (fun _ _ => 0) (fun _ => -pin i)) i

def pickup (S : Body I O) (j : Z O) : Vec (Full I O) :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => pin aux) (fun o => embed (output S o))) j

def attach (S : Body I O) (j : Z O) : Sq (Full I O) :=
  (σ O:ℝ) • W (f j) hub + J (pin (g j)) (pickup S j)

def base (S : Body I O) : Sq (Full I O) := drift S + ∑ j, attach S j

variable {S : Body I O} {p : ℕ} {U : Point p → Body I O}

omit [Fintype O] in
theorem plain_skew (h : Pattern U) {s : Point p}
    {w : Vec I} {u : Vec O} (b : (U s).Balanced w u) :
    (initial (U s)).transpose = -initial (U s) := by
  let M := initial (U s)
  have k (x : Vec I) : M.mulVec x = (U s).K 0 x := funext fun i => ((h.free i).basis s 0 x).symm
  have eq (x : Vec I) : ∑ i, x i * M.mulVec x i = 0 := k x ▸ b.plain x
  have cross (x y : Vec I) :
      (∑ i, x i * M.mulVec y i) + (∑ i, y i * M.mulVec x i) = 0 := by
    have a := eq (x+y)
    simp only [Matrix.mulVec_add,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib,eq,
      zero_add,add_zero] at a
    exact (add_comm _ _).trans a
  change M.transpose = -M
  ext i j
  apply eq_neg_of_add_eq_zero_left
  simpa [Matrix.mulVec,dotProduct,pin,mul_ite,ite_mul] using cross (pin j) (pin i)

omit [Fintype I] [Fintype O] in
theorem restrict_pin (i : I) : pin (orig i : Full I O) ∘ orig = pin i := by
  ext j; simp [pin,orig]

omit [Fintype I] [Fintype O] in
theorem aux_pin (j : Unit ⊕ Unit ⊕ Z O × Bool) :
    pin (Sum.inr j : Full I O) ∘ orig = 0 := by
  ext i; simp [pin,orig]

omit [Fintype O] in
theorem pickup_col {s : Point p} {w : Vec I} {u : Vec O} (b : (U s).Balanced w u)
    (j : Z O) (k : Full I O) : pickup (U s) j k = row (U s) 0 j (pin k) := by
  rcases j with _|_|o
  · rfl
  · simp [pickup,row,pin,eq_comm]
  change embed (output _ o) k = (U s).C 0 o (pin k ∘ orig)
  rcases k with i|k
  · rw [show Sum.inl i = (orig i : Full I O) by rfl,restrict_pin]
    rfl
  rw [aux_pin,b.basis]
  simp [embed]

omit [Fintype O] in
theorem drift_orig (h : Pattern U) (s : Point p) (i : I) (k : Full I O) :
    drift (U s) (orig i) k = (U s).K 0 (pin k ∘ orig) i := by
  change embed (initial _ i) k = _
  rcases k with j|k
  · rw [show Sum.inl j = (orig j : Full I O) by rfl,restrict_pin]
    rfl
  rw [aux_pin]
  have z : (U s).K 0 0 i = ∑ l, (U s).K 0 (pin l) i * (0 : Vec I) l := (h.free i).basis s 0 0
  rw [z]
  simp [embed]

omit [Fintype I] in
theorem attach_orig (S : Body I O) (i : I) (k : Full I O) :
    ∑ j, attach S j (orig i) k = -pull S 0 (pin k) i := by
  simp [attach,W,J,Matrix.vecMulVec_apply,pickup,embed,orig,hub,f,g,plane,aux,site,
    Fintype.sum_sum_type,pin,pull,output,Finset.sum_neg_distrib,eq_comm]

omit [Fintype I] in
theorem attach_aux (S : Body I O) (k : Full I O) :
    ∑ j, attach S j aux k = -pin k (g anchor) := by
  simp [attach,W,J,Matrix.vecMulVec_apply,pickup,embed,hub,f,g,plane,aux,anchor,
    Fintype.sum_sum_type,pin,eq_comm]

omit [Fintype I] [Fintype O] in
theorem pickup_off (S : Body I O) (j : Z O) : off (pickup S j) := by
  rcases j with _|_|o
  · exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  · simp [off,pickup,pin,hub,f,g,plane,aux]
  exact off_embed _

omit [Fintype I] in
theorem attach_hub (S : Body I O) (k : Full I O) :
    ∑ j, attach S j hub k = -(σ O:ℝ) * ∑ j, pin k (f j) := by
  simp only [attach,W,J,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,fun j => (pickup_off S j).1,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pin,hub,f,g,plane,eq_comm]; split_ifs <;> simp_all

omit [Fintype I] in
theorem attach_f (S : Body I O) (j : Z O) (k : Full I O) :
    ∑ l, attach S l (f j) k = (σ O:ℝ) * pin k hub := by
  simp only [attach,W,J,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,fun l => (pickup_off S l).2.1 j]
  simp [pin,hub,f,g,plane,ite_mul,mul_ite,eq_comm]; split_ifs <;> simp_all

omit [Fintype I] in
theorem attach_g (S : Body I O) (j : Z O) (k : Full I O) :
    ∑ l, attach S l (g j) k = pickup S j k := by
  simp only [attach,W,J,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,fun l => (pickup_off S l).2.2 j]
  simp [pin,hub,f,g,plane,ite_mul]

theorem base_eq (h : Pattern U) {s : Point p} {w : Vec I} {u : Vec O}
    (b : (U s).Balanced w u) (ω : Z O → ℚ) (i k : Full I O) :
    base (U s) i k = damped (U s) ω 0 (pin k) i := by
  rw [base,Matrix.add_apply,Matrix.sum_apply]
  rcases i with i|⟨⟩|⟨⟩|⟨j,_|_⟩
  · change drift _ (orig i) k + ∑ l, attach _ l (orig i) k = _
    rw [drift_orig h,attach_orig]
    rfl
  · change 0 + ∑ l, attach _ l aux k = _
    rw [attach_aux,zero_add]; rfl
  · change -pin hub k + ∑ l, attach _ l hub k = -pin k hub - (σ O:ℝ)*∑ l, pin k (f l)
    rw [attach_hub,neg_mul,← sub_eq_add_neg]; simp [pin,eq_comm]
  · change -pin (f j) k + ∑ l, attach _ l (f j) k = rotor (U s) ω 0 (pin k) j false
    rw [attach_f]; simp [rotor,pin,eq_comm]; split_ifs <;> ring
  change -pin (g j) k + ∑ l, attach _ l (g j) k = rotor (U s) ω 0 (pin k) j true
  rw [attach_g, pickup_col b]; simp [rotor,pin,eq_comm]; split_ifs <;> ring

end SwitchingUES.Supplement.Tag
