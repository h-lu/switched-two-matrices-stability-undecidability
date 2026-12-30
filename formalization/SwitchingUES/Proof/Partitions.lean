module

public import SwitchingUES.Proof.Shift

/-! Finite positive-length holds, including concatenation and truncation. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology Interval
namespace SwitchingUES

variable {m n : ℕ} {A : Family m n} {B D Φ Ψ : ℝ → Mat n ℝ} {K s t T : ℝ}

def Cell (A : Family m n) (B : ℝ → Mat n ℝ) (a b : ℝ) :=
  a < b ∧ ∃ i : Fin m, ∀ᵐ x ∂volume.restrict (Ico a b), B x = A i

def Tiled (A : Family m n) (B : ℝ → Mat n ℝ) (T : ℝ) :=
  ∃ (k : ℕ) (u : ℕ → ℝ), u 0 = 0 ∧ u k = T ∧ ∀ i < k, Cell A B (u i) (u (i+1))

theorem tiled_nil (A : Family m n) (B : ℝ → Mat n ℝ) : Tiled A B 0 :=
  ⟨0,fun _ => 0,rfl,rfl,by simp⟩

theorem tiled_single (A : Family m n) (i : Fin m) (ht : 0 ≤ t) :
    Tiled A (fun _ => A i) t := by
  rcases ht.eq_or_lt with e|e
  · rw [← e]; exact tiled_nil _ _
  refine ⟨1,fun k => k*t,by simp,by simp,?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact ⟨by simpa using e,i,.of_forall fun _ => rfl⟩

theorem Cell.sub {u : ℝ} (h : Cell A B s t) (hu : s < u) (hut : u ≤ t) :
    Cell A B s u := by
  obtain ⟨_,i,e⟩ := h
  exact ⟨hu,i,e.filter_mono (ae_mono (Measure.restrict_mono_set _
    (Ico_subset_Ico_right hut)))⟩

theorem Tiled.congr (h : Tiled A B T) (e : B =ᵐ[volume.restrict (Ico 0 T)] D) :
    Tiled A D T := by
  obtain ⟨k,u,h0,he,f⟩ := h
  have hm : MonotoneOn u (Iic k) :=
    (strictMonoOn_Iic_of_lt_succ (fun i hi => (f i hi).1)).monotoneOn
  refine ⟨k,u,h0,he,fun i hi => ?_⟩
  have hs : Ico (u i) (u (i+1)) ⊆ Ico 0 T := by
    apply Ico_subset_Ico
    · exact h0.symm.le.trans (hm (Nat.zero_le k) hi.le (Nat.zero_le _))
    exact (hm (show i+1 ≤ k from hi) (le_refl k) hi).trans_eq he
  obtain ⟨hlt,j,hj⟩ := f i hi
  exact ⟨hlt,j,EventuallyEq.trans (e.symm.filter_mono
    (ae_mono (Measure.restrict_mono_set _ hs))) hj⟩

theorem Tiled.truncate (h : Tiled A B T) (ht : 0 ≤ t) (htT : t ≤ T) :
    Tiled A B t := by
  classical
  obtain ⟨k,u,h0,he,f⟩ := h
  have ex : ∃ j, t ≤ u j := ⟨k,he.symm ▸ htT⟩
  let j := Nat.find ex
  have hle : j ≤ k := Nat.find_min' ex (htT.trans_eq he.symm)
  have htl : t ≤ u j := Nat.find_spec ex
  let v (i : ℕ) := if i < j then u i else t
  refine ⟨j,v,?_,by simp [v],?_⟩
  · by_cases z : 0 < j
    · simp [v,z,h0]
    have e : j = 0 := by omega
    rw [e,h0] at htl
    simp [v,e,le_antisymm ht htl]
  intro i hi
  rw [show v i = u i from ite_eq_left hi]
  have e := f i (hi.trans_le hle)
  by_cases hs : i+1 < j
  · simpa [v,hs] using e
  rw [show v (i+1) = t from ite_eq_right hs]
  have hlt : u i < t := not_le.mp (Nat.find_min ex hi)
  exact e.sub hlt (by rwa [show i+1 = j by omega])

theorem cell_shift {a b : ℝ} (h : Cell A (shift B s) a b) :
    Cell A B (s+a) (s+b) := by
  obtain ⟨hlt,i,h⟩ := h
  refine ⟨by linarith,i,(ae_restrict_iff' measurableSet_Ico).mpr ?_⟩
  filter_upwards [(measurePreserving_sub_right volume s).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ico).mp h)] with x hx
  intro h'
  have h'' : x-s ∈ Ico a b := ⟨by linarith [h'.1],by linarith [h'.2]⟩
  simpa [shift] using hx h''

theorem Tiled.append (h : Tiled A B s) (d : Tiled A (shift B s) t) : Tiled A B (s+t) := by
  obtain ⟨k,u,h0,he,f⟩ := h
  obtain ⟨l,v,d0,de,g⟩ := d
  let w (i : ℕ) := if i < k then u i else s+v (i-k)
  have left (i : ℕ) (h : i ≤ k) : w i = u i := by
    rcases h.eq_or_lt with rfl|hi
    · simp [w,d0,he]
    exact ite_eq_left hi
  have right (i : ℕ) : w (k+i) = s+v i := by simp [w,not_lt_of_ge]
  refine ⟨k+l,w,(left 0 (Nat.zero_le _)).trans h0,by rw [right,de],?_⟩
  intro i hi
  by_cases h : i < k
  · rw [left i h.le,left _ h]
    exact f i h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [right,add_assoc,right]
  exact cell_shift (g j (by omega))

theorem tiled_splice (h : Tiled A B s) (d : Tiled A D t) : Tiled A (splice B D s) (s+t) := by
  apply Tiled.append
  · refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using (ite_eq_left hx.2).symm
  exact d.congr ((shift_splice B D s).symm.filter_mono
    (ae_mono (Measure.restrict_mono_set _ Ico_subset_Ici_self)))

theorem tiled_local (h : ∀ k : ℕ, Tiled A B k) : LocalHolds A B := by
  intro T hT
  obtain ⟨k,hk⟩ := exists_nat_gt T
  obtain ⟨l,u,h0,he,f⟩ := (h k).truncate hT.le hk.le
  refine ⟨l,u,?_,h0,he,f⟩
  by_contra! hz
  exact hT.ne (h0.symm.trans (by simpa [Nat.eq_zero_of_le_zero hz] using he))

end SwitchingUES
