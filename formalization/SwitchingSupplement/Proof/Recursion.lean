module

public import SwitchingSupplement.Proof.Records

/-! Total computations by bounded branching recursion, using the actual partial program numbering. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Programs


open Computable Encodable
open Nat.Partrec (Code)

variable {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited X] [Inhabited Y]

def read (X : Type) [Primcodable X] [Inhabited X] (n : ℕ) := (decode (α := X) n).getD default

@[simp] theorem read_encode (x : X) : read X (Encodable.encode x) = x := by simp [read]

theorem cRead : Computable (read X) := option_getD Computable.decode (const _)

theorem recursive {f : X → Y} (m : X → ℕ) (step : X → (X →. Y) →. Y)
    (hs : ∀ G : Code → X →. Y, Partrec₂ G → Partrec₂ (fun c x => step x (G c)))
    (ok : ∀ x (g : X →. Y), (∀ y, m y < m x → f y ∈ g y) → f x ∈ step x g) :
    Computable f := by
  let G := fun (c : Code) (x : X) => (c.eval (Encodable.encode x)).map (read Y)
  have hg : Partrec₂ G :=
    (Code.eval_part.comp fst (Computable.encode.comp snd)).map
      (g := fun _ => read Y) (cRead.comp snd)
  have h : Partrec₂ (fun c : Code => fun n : ℕ =>
      (step (read X n) (G c)).map Encodable.encode) :=
    ((hs G hg).comp fst (cRead.comp snd)).map (g := fun _ => Encodable.encode)
      (Computable.encode.comp snd)
  obtain ⟨c,e⟩ := Code.fixed_point₂ h
  apply (hg.comp (const c) Computable.id).of_eq_tot
  intro x
  induction x using (measure m).wf.induction with
  | h x ih =>
    have eq : c.eval (Encodable.encode x) = (step x (G c)).map Encodable.encode := by
      simpa only [read_encode] using congrFun e (Encodable.encode x)
    change f x ∈ (c.eval (Encodable.encode x)).map (read Y)
    rw [eq]
    exact (Part.mem_map_iff _).mpr ⟨_,(Part.mem_map_iff _).mpr ⟨_,ok _ _ ih,rfl⟩,read_encode _⟩

omit [Inhabited X] [Inhabited Y] in
theorem branch {b : X → Bool} {p q : X →. Y} (cb : Computable b)
    (cp : Partrec p) (cq : Partrec q) :
    Partrec fun x => if b x then p x else q x :=
  (Partrec.cond cb cp cq).of_eq fun x => by cases b x <;> rfl

omit [Inhabited X] [Inhabited Y] in
theorem pjoin {a b : X →. Y} {combine : X × Y × Y → Y}
    (ha : Partrec a) (hb : Partrec b) (hc : Computable combine) :
    Partrec fun x => (a x).bind (fun j => (b x).map fun k => combine (x,j,k)) := by
  apply ha.bind (g := fun x j => (b x).map fun k => combine (x,j,k))
  have h : Partrec fun w : X × Y => b w.1 := hb.comp fst
  apply h.map (g := fun w k => combine (w.1,w.2,k))
  exact hc.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))

theorem binary {f : ℕ → X → Y} (z : X → Y) (a b : ℕ × X → X)
    (combine : (ℕ × X) × Y × Y → Y) (hz : Computable z)
    (ha : Computable a) (hb : Computable b) (hc : Computable combine)
    (h0 : ∀ x, f 0 x = z x) (step : ∀ n x, f (n+1) x =
      combine ((n,x),f n (a (n,x)),f n (b (n,x)))) :
    Computable (fun w : ℕ × X => f w.1 w.2) := by
  let input := fun w : ℕ × X => (w.1 - 1,w.2)
  let l := fun w : ℕ × X => (w.1 - 1, a (input w))
  let r := fun w : ℕ × X => (w.1 - 1, b (input w))
  let u := fun (w : ℕ × X) (g : ℕ × X →. Y) =>
    if decide (w.1 = 0) then Part.some (z w.2)
    else (g (l w)).bind fun j => (g (r w)).map fun k => combine (input w,j,k)
  apply recursive Prod.fst u
  · intro G hg
    have hi : Computable input := by unfold input; fun_prop
    have hl : Computable l := by unfold l; fun_prop
    have hr : Computable r := by unfold r; fun_prop
    refine branch (p := fun w : Code × ℕ × X => Part.some (z w.2.2))
      (q := fun w : Code × ℕ × X => (G w.1 (l w.2)).bind fun j =>
        (G w.1 (r w.2)).map fun k => combine (input w.2,j,k))
      (b := fun w : Code × (ℕ × X) => decide (w.2.1 = 0)) (by fun_prop)
      (hz.comp (snd.comp snd)).partrec ?_
    apply pjoin (a := fun w : Code × ℕ × X => G w.1 (l w.2))
      (b := fun w => G w.1 (r w.2)) (combine := fun w => combine (input w.1.2,w.2))
    · exact hg.comp fst (hl.comp snd)
    · exact hg.comp fst (hr.comp snd)
    exact hc.comp ((hi.comp (snd.comp fst)).pair snd)
  rintro ⟨_|n,x⟩ g ih
  · simp [u,h0]
  change f (n+1) x ∈ (g (n,a (n,x))).bind
    (fun j => (g (n,b (n,x))).map fun k => combine ((n,x),j,k))
  exact Part.mem_bind_iff.mpr ⟨_,ih (n,a (n,x)) (Nat.lt_succ_self _),
    (Part.mem_map_iff _).mpr ⟨_,ih (n,b (n,x)) (Nat.lt_succ_self _),(step n x).symm⟩⟩


theorem forked {f : X → Y} (m : X → ℕ) (leaf : X → Bool) (z : X → Y)
    (a b : X → X) (combine : X × Y × Y → Y) (hl : Computable leaf)
    (hz : Computable z) (ha : Computable a) (hb : Computable b) (hc : Computable combine)
    (last : ∀ x, leaf x = true → f x = z x) (step : ∀ x, leaf x = false →
      m (a x) < m x ∧ m (b x) < m x ∧ f x = combine (x, f (a x), f (b x))) :
    Computable f := by
  let u := fun x (g : X →. Y) => if leaf x then Part.some (z x)
      else (g (a x) : Part Y).bind (fun j => (g (b x) : Part Y).map (fun k => combine (x,j,k)))
  apply recursive m u
  · intro G hg
    refine branch (p := fun w : Code × X => Part.some (z w.2))
      (q := fun w : Code × X => (G w.1 (a w.2)).bind fun j =>
        (G w.1 (b w.2)).map fun k => combine (w.2,j,k))
      (hl.comp snd) (hz.comp snd).partrec ?_
    apply pjoin (a := fun w : Code × X => G w.1 (a w.2))
      (b := fun w => G w.1 (b w.2)) (combine := fun w => combine (w.1.2,w.2))
    · exact hg.comp fst (ha.comp snd)
    · exact hg.comp fst (hb.comp snd)
    exact hc.comp ((snd.comp fst).pair snd)
  intro x g ih
  unfold u
  cases e : leaf x with
  | true => exact Part.mem_some_iff.mpr (last _ e)
  | false =>
    obtain ⟨a',b',k⟩ := step _ e
    simp only [Bool.false_eq_true,ite_false,Part.mem_bind_iff,Part.mem_map_iff]
    exact ⟨_,ih _ a',_,ih _ b',k.symm⟩

end SwitchingUES.Supplement.Programs
