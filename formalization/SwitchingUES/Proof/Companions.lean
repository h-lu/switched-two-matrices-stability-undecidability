module

public import SwitchingUES.Proof.Certificate

/-! Companion coordinates enforce all bounds as equations, including for the incoming witnesses. -/

@[expose] public noncomputable section

namespace SwitchingUES.Registers

open Turing PartrecToTM2
open Nat.Partrec (Code)


abbrev Cell (K : Type) := Unit ⊕ Key ⊕ K
abbrev Full (K : Type) := Cell K ⊕ Cell K ⊕ Bool

variable {K : Type}
abbrev Vertex (K : Type) := Full K → ℝ

def spin (a : Vertex K) : Plane := (a (.inr (.inr false)), a (.inr (.inr true)))

def good (a : Vertex K) :=
  circle (spin a) ∧ ∀ i : Cell K,
    a (.inl i)^2 + a (.inr (.inl i))^2 = a (.inl i)

namespace good
variable {a : Vertex K}

theorem unit (h : good a) (i : Cell K) : a (.inl i) ∈ I := by
  have eq := h.2 i
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (a (.inl i)-1)]

theorem bound (h : good a) (i : Full K) : |a i| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  rcases i with j | j | b
  · nlinarith [h.2 j,(h.unit j).2]
  · nlinarith [h.2 j,(h.unit j).2]
  · have e : a (.inr (.inr false)) ^ 2 + a (.inr (.inr true)) ^ 2 = 1 := h.1
    cases b <;> nlinarith

def node (h : good a) : CodeVec := fun i => ⟨_,h.unit (.inr (.inl i))⟩
def wit (h : good a) : K → I := fun i => ⟨_,h.unit (.inr (.inr i))⟩
def param (h : good a) : I := ⟨_,h.unit (.inl ())⟩

end good

def includeCell (s : I) (x : CodeVec) (w : K → I) : Cell K → I :=
  Sum.elim (fun _ => s) (Sum.elim x w)

def vertex (s : I) (x : CodeVec) (w : K → I) (p : Plane) : Vertex K :=
  let c := includeCell s x w
  Sum.elim (fun i => (c i).val)
    (Sum.elim (fun i => Real.sqrt ((c i).val - (c i).val^2)) (fun b => if b then p.2 else p.1))

theorem vertex_good (s : I) (x : CodeVec) (w : K → I) {p : Plane} (h : circle p) :
    good (vertex s x w p) := by
  refine ⟨h,fun i => ?_⟩
  let u := includeCell s x w i
  change u.val ^ 2 + Real.sqrt (u.val-u.val^2)^2 = u.val
  rw [Real.sq_sqrt (by nlinarith [u.property.1,u.property.2])]
  ring

def slot : Full K := .inl (.inl ())

def readEdge (a b : Vertex K) : Port ⊕ K → ℝ :=
  Sum.elim (Sum.elim (fun _ => a slot)
    (Sum.elim (fun i => a (.inl (.inr (.inl i)))) (fun i => b (.inl (.inr (.inl i))))))
    (fun i => b (.inl (.inr (.inr i))))

variable {u : Prog}

def Certificate.edge (C : Certificate u K) (a b : Vertex K) :=
  good a ∧ good b ∧ a slot = b slot ∧ spin b = turn (spin a) ∧ C.F (readEdge a b) = 0

theorem Certificate.infinite (C : Certificate u K) (s : I) :
    (∃ f : ℕ → Vertex K, (∀ n, C.edge (f n) (f (n+1))) ∧ ∀ n, f n slot = s.val)
      ↔ Endless (links u s) := by
  constructor
  · rintro ⟨f,hf,hs⟩
    have h (n) := (hf n).1
    refine ⟨fun i => (h i).node, fun i => ?_⟩
    have he : s = (h i).param := Subtype.ext (hs i).symm
    change links u s (h i).node (h (i+1)).node
    rw [he,C.spec]
    exact ⟨(h (i+1)).wit,(hf i).2.2.2.2⟩
  · rintro ⟨f,hf⟩
    choose w hw using fun n => (C.spec _ _ _).1 (hf n)
    let g (n : ℕ) := vertex s (f n) (w (n-1)) (clockPoint n)
    have hg (n) : good (g n) := vertex_good _ _ _ (clock_circle n)
    exact ⟨g, fun n => ⟨hg n, hg (n+1), rfl, clock_next n, hw n⟩, fun _ => rfl⟩

end SwitchingUES.Registers
