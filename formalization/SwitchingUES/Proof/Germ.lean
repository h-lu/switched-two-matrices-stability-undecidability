module

public import SwitchingUES.Proof.Enlargement

/-! Rational expressions in tensor entries on a chart, carrying a first variation and a test on all sample points. -/

@[expose] public noncomputable section

open MvPolynomial
namespace SwitchingUES.Tensors

variable {I J : Type} {m n : ℕ}


structure Probe (A I : Type) where
  V : A → I → ℂ
  x : A
  δ : RingOf I → ℂ
  diff : Tangent (V x) δ

namespace Probe
variable {A : Type} (D : Probe A I)

def ev (u : A) : QPoly I →+* ℂ := (eval (D.V u)).comp ofRat
def df (P : QPoly I) := D.δ (ofRat P)

theorem df_add (P Q : QPoly I) : D.df (P+Q) = D.df P + D.df Q := by
  simp only [df,map_add,D.diff.add]

theorem df_mul (P Q : QPoly I) : D.df (P*Q) =
    D.ev D.x P * D.df Q + D.ev D.x Q * D.df P := by
  simp only [df,map_mul,D.diff.mul,ev,RingHom.comp_apply]

def Tests (S : Set A) := ∀ P, (∀ u ∈ S, D.ev u P = 0) → D.ev D.x P = 0 ∧ D.df P = 0

def Germ (f : A → ℂ) (a : ℂ) :=
  ∃ P Q, D.ev D.x Q ≠ 0 ∧ (∀ u, D.ev u Q ≠ 0 → D.ev u P = D.ev u Q * f u) ∧
    D.df P = D.df Q * f D.x + D.ev D.x Q * a

def Has (f : A → ℂ) := ∃ a, D.Germ f a

theorem df_one : D.df 1 = 0 := by simpa [df] using D.diff.const 1

theorem polynomial (P : QPoly I) : D.Germ (fun u => D.ev u P) (D.df P) :=
  ⟨P,1,by simp,by simp,by simp [D.df_one]⟩

theorem coord (i : I) : D.Germ (fun u => D.V u i) (D.δ (X i)) := by
  simpa [ev,df,ofRat] using D.polynomial (X i)

theorem rat (a : ℚ) : D.Germ (fun _ => (a:ℂ)) 0 := by
  simpa [ev,df,ofRat,D.diff.const] using D.polynomial (C a)

theorem zero : D.Germ (fun _ => 0) 0 := by simpa using D.rat 0
theorem one : D.Germ (fun _ => 1) 0 := by simpa using D.rat 1

variable {D} {S : Set A} {f g : A → ℂ} {a b : ℂ}

namespace Germ

theorem has (h : D.Germ f a) : D.Has f := ⟨_,h⟩

theorem congr (h : D.Germ f a) (e : ∀ x, f x = g x) (d : a = b) : D.Germ g b :=
  (funext e : f = g) ▸ d ▸ h

theorem add (h : D.Germ f a) (k : D.Germ g b) :
    D.Germ (fun u => f u + g u) (a+b) := by
  obtain ⟨P,Q,hq,ep,dp⟩ := h
  obtain ⟨R,T,ht,er,dr⟩ := k
  refine ⟨P*T+R*Q,Q*T,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · intro u hu
    rw [map_mul,mul_ne_zero_iff] at hu
    rw [map_add,map_mul,map_mul,map_mul,ep u hu.1,er u hu.2]
    ring
  · rw [D.df_add,D.df_mul,D.df_mul,D.df_mul,map_mul,ep _ hq,er _ ht,dp,dr]
    ring

theorem mul (h : D.Germ f a) (k : D.Germ g b) :
    D.Germ (fun u => f u * g u) (a * g D.x + f D.x * b) := by
  obtain ⟨P,Q,hq,ep,dp⟩ := h
  obtain ⟨R,T,ht,er,dr⟩ := k
  refine ⟨P*R,Q*T,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · intro u hu
    rw [map_mul,mul_ne_zero_iff] at hu
    rw [map_mul,map_mul,ep u hu.1,er u hu.2]
    ring
  · rw [D.df_mul,D.df_mul,map_mul,ep _ hq,er _ ht,dp,dr]
    ring

theorem neg (h : D.Germ f a) : D.Germ (fun u => -f u) (-a) := by
  simpa using (D.rat (-1)).mul h

theorem sub (h : D.Germ f a) (k : D.Germ g b) :
    D.Germ (fun u => f u - g u) (a-b) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem inv (h : D.Germ f a) (hf : f D.x ≠ 0) :
    D.Germ (fun u => (f u)⁻¹) (-a / f D.x^2) := by
  obtain ⟨P,Q,hq,ep,dp⟩ := h
  refine ⟨Q*Q,P*Q,by rw [map_mul,ep _ hq]; exact mul_ne_zero (mul_ne_zero hq hf) hq,?_,?_⟩
  · intro u hu
    rw [map_mul,mul_ne_zero_iff] at hu
    have hz := right_ne_zero_of_mul (ep u hu.2 ▸ hu.1 : D.ev u Q * f u ≠ 0)
    rw [map_mul,map_mul,ep u hu.2]
    field_simp
  · rw [D.df_mul,D.df_mul,map_mul,ep _ hq,dp]
    field_simp
    ring

theorem sum {κ : Type} {F : κ → A → ℂ} {d : κ → ℂ} (s : Finset κ)
    (h : ∀ i ∈ s, D.Germ (F i) (d i)) :
    D.Germ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Germ

theorem Tests.germ (h : D.Tests S) (k : D.Germ f a) (e : ∀ u ∈ S, f u = 0) :
    f D.x = 0 ∧ a = 0 := by
  obtain ⟨P,Q,hq,ep,dp⟩ := k
  obtain ⟨hp,hd⟩ := h (P*Q) (by
    intro u hu
    rw [map_mul]
    by_cases hz : D.ev u Q = 0
    · rw [hz,mul_zero]
    · rw [ep _ hz,e _ hu,mul_zero,zero_mul])
  rw [map_mul,ep _ hq] at hp
  have hf := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hq)).resolve_left hq
  rw [D.df_mul,ep _ hq,dp,hf,mul_zero,mul_zero,zero_add,zero_mul,zero_add] at hd
  exact ⟨hf,(mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hq)).resolve_left hq⟩

theorem Tests.restrict (h : D.Tests S) (k : D.Has f) (e : f D.x ≠ 0) :
    D.Tests {u ∈ S | f u ≠ 0} := by
  obtain ⟨_,P,Q,hq,ep,_⟩ := k
  let R := P*Q
  have hr : D.ev D.x R ≠ 0 := by
    unfold R
    rw [map_mul,ep _ hq]
    exact mul_ne_zero (mul_ne_zero hq e) hq
  intro T ht
  obtain ⟨hz,hd⟩ := h (R*T) (by
    intro u hu
    rw [map_mul]
    by_cases hs : D.ev u R = 0
    · rw [hs,zero_mul]
    · rw [ht u ⟨hu,?_⟩,mul_zero]
      change D.ev u (P*Q) ≠ 0 at hs
      rw [map_mul,mul_ne_zero_iff] at hs
      exact fun hf => hs.1 (by rw [ep _ hs.2,hf,mul_zero]))
  rw [map_mul] at hz
  have h₀ := (mul_eq_zero.mp hz).resolve_left hr
  rw [D.df_mul,h₀,zero_mul,add_zero] at hd
  exact ⟨h₀,(mul_eq_zero.mp hd).resolve_left hr⟩

end Probe
end SwitchingUES.Tensors
