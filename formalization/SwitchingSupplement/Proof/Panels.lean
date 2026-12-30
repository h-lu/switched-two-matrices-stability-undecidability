module

public import SwitchingSupplement.Proof.Detect

/-! A finite set of rational linear tests forces the normalized panel conditions. Existence uses finite generation and the previously proved regularity of the full ideal. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Lift


open Pencils Tensors MvPolynomial Waves
open scoped Classical

variable {n k m r : ℕ} {B : Setup n k} {E : EdgeSystem k}

def sample (B : Setup n k) (E : EdgeSystem k) (u : Vec (GridIx n)) :=
  ∃ (p : Phase) (a : Waves.Data k) (z : ℂ),
    p.circle ∧ Valid E a ∧ energy (B.position p (cx a)) z = 1 ∧
      cx u = showAt (B.position p (cx a)) z p

def px (u : Panel n) (i : Ax n) := u (cell i,none)
def pz (u : Panel n) := u (zcell,none)
def ph (u : Panel n) : Phase := fun b => u (none,some b)

def restored (B : Setup n k) (E : EdgeSystem k) (u : Panel n) :=
  u = showAt (px u) (pz u) (ph u) ∧ energy (px u) (pz u) = 1 ∧ (ph u).circle ∧
    (ph u true ≠ 0 → ∃ c, px u = B.position (ph u) c ∧ ∀ a, c = cx a → Valid E a)

@[simp] theorem px_show (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    px (showAt x z p) = x := funext (show_x _ _ _)
@[simp] theorem pz_show (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    pz (showAt x z p) = z := show_z ..
@[simp] theorem ph_show (x : Ax n → ℂ) (z : ℂ) (p : Phase) :
    ph (showAt x z p) = p := funext (show_p _ _ _)

def passes (B : Setup n k) (E : EdgeSystem k) (W : TestRows (GridIx n) m r) :=
  (∀ u, sample B E u → zeroes W (power m u)) ∧
  ∀ u : Panel n, u base = 1 → zeroC W (pureVec m u) → restored B E u

theorem sample.ray {u : Vec (GridIx n)} (a : sample B E u) : Ray (B.rows E) u := by
  obtain ⟨p,c,z,hp,hc,he,e⟩ := a
  intro f hf w
  exact hf _ ⟨w,p,_,z,c,hp,he,hc,rfl,by rw [e]⟩

theorem restores {u : Panel n} (h : ∀ p ∈ B.rows E, eval u (ofRat p) = 0)
    (hb : u base = 1) : restored B E u := by
  have a : (Lens.point u).Accept B E := fun p hp => ⟨h _ hp,rfl⟩
  obtain ⟨x,z,p,e,b,g⟩ := a.unit hb
  have f := a.finite e g
  change u = _ at e
  rw [restored,e,px_show,pz_show,ph_show]
  exact ⟨rfl,b,g,f⟩

def envelope (B : Setup n k) (E : EdgeSystem k) (T : Tensor m (GridIx n)) :=
  ∀ f : Row (Tuple m (GridIx n)), (∀ u, sample B E u → act f (power m u) = 0) → act f T = 0

theorem rows_exist (B : Setup n k) (E : EdgeSystem k) (m : ℕ) :
    ∃ r, ∃ W : TestRows (GridIx n) m r, ∀ T, zeroes W T ↔ envelope B E T := by
  apply finite
  exact fun _ h f e => h f (fun _ a => a f e)

theorem envelope.forms {T : Tensor m (GridIx n)} (a : envelope B E T)
    {f : Tensor m (GridIx n) → ℝ} (h : Form f) (g : ∀ u, sample B E u → f (power m u) = 0) :
    f T = 0 := by
  obtain ⟨v,hv⟩ := h
  exact (hv T).trans (a v fun u t => (hv _).symm.trans (g u t))

theorem envelope.rows {T : Tensor m (GridIx n)} (a : envelope B E T) :
    Constraints (B.rows E) (fun _ => 1) T := by
  refine ⟨fun w u he => sub_eq_zero.mp ?_,fun w => by simp [flipSign],fun f hf q =>
    a.forms (row_form _ _) (fun _ hu => hu.ray.row_zero hf q m)⟩
  exact a.forms ((Form.get w).sub (.get u)) (fun _ _ => sub_eq_zero.mpr (symm_power m _ _ _ he))

theorem restrict_rows (B : Setup n k) (E : EdgeSystem k) :
    ∃ b, ∀ m ≥ b, ∀ r, ∀ W : TestRows (GridIx n) m r,
      (∀ T, zeroes W T ↔ envelope B E T) → passes B E W := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := RingOf (GridIx n)) (complexRows (B.rows E))).mp (IsNoetherian.noetherian _)
  choose f hf ef using fun i : ↥s => (show ∃ f ∈ B.rows E, ofRat f = i.val from hs i.property)
  choose N hN using fun i => read_complex (f i) base
  refine ⟨Finset.univ.sup N,fun m hm r W e => ⟨fun u hu => (e _).mpr (fun _ a => a _ hu),?_⟩⟩
  intro u hb hw
  refine restores (fun p hp => ?_) hb
  have a : ofRat p ∈ Ideal.span (s : Set (RingOf (GridIx n))) := by
    change ofRat p ∈ Submodule.span (RingOf (GridIx n)) (s : Set _)
    rw [← he]
    exact Submodule.subset_span ⟨p,hp,rfl⟩
  refine root_span (G := (s : Set (RingOf (GridIx n)))) ?_ _ a
  intro q hq
  let i : ↥s := ⟨q,hq⟩
  obtain ⟨w,ew⟩ := hN i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm)
  have g (y) (hy : sample B E y) : act w (power m y) = 0 := by
    have d : cx y base = 1 := by
      obtain ⟨_,_,_,_,_,_,hh⟩ := hy
      rw [hh,show_base]
    apply Complex.ofReal_eq_zero.mp
    rw [← pure_cx,ew _ d]
    simpa using hy.ray _ (hf i) 1
  have d := (zero_parts _ _).mp hw
  have z : cAct w (pureVec m u) = 0 :=
    Complex.ext ((parts _ _).1.trans ((e _).mp d.1 w g)) ((parts _ _).2.trans ((e _).mp d.2 w g))
  exact (congrArg (eval u) (ef i).symm).trans ((ew u hb).symm.trans z)


theorem separates_of {W : TestRows (GridIx n) (m+1) r}
    (g : ∀ v, Control v → Good (B.ideal E v) base (complexSigns signs) (m+1))
    (h : ∀ T, zeroes W T ↔ envelope B E T) (b : Bool) :
    separates B.U.grid base signs W b := by
  intro v hv T a e
  have d := (h _).mp (e _ le_rfl).1
  have k : Kills (B.ideal E v) (moment (T 0)) :=
    trapped B.U.grid_aff hv a (fun t ht => ((h _).mp (e t ht).1).rows)
  apply d.rows.1.detect
  have p := (e _ le_rfl).2
  cases b
  · apply (g _ hv).inj _ (moment_grade _) k
    apply Grade.zero (Grade.slice (moment_grade (T 0)) base)
    intro w
    rw [slice_apply,← word_cons,d.rows.1.read]
    simp only [blind,Bool.false_eq_true,ite_false] at p
    rw [p,Complex.ofReal_zero]
  simp only [blind,ite_true] at p
  apply (g _ hv).sep _ (moment_grade _) k
  · exact Constraints.even (G := B.rows E) ⟨d.rows.1,p.1,d.rows.2.2⟩
  rw [← const_word,d.rows.1.read,p.2,Complex.ofReal_zero]

def certified (B : Setup n k) (E : EdgeSystem k) (W : TestRows (GridIx n) (m+1) r) :=
  passes B E W ∧ ∀ b, separates B.U.grid base signs W b

theorem certify (B : Setup n k) (E : EdgeSystem k) :
    ∃ b, ∀ m ≥ b, ∃ r, ∃ W : TestRows (GridIx n) (m+1) r, certified B E W := by
  obtain ⟨b,hb⟩ := restrict_rows B E
  obtain ⟨d,hd,gd⟩ := B.U.grid_aff.degree (complexRows (B.rows E)) (fun v hv => B.regularity E hv) b
  refine ⟨d,fun m hm => ?_⟩
  obtain ⟨r,W,h⟩ := rows_exist B E (m+1)
  exact ⟨r,W,hb _ (by omega) _ _ h,separates_of
    (B := B) (E := E) (fun v hv => (gd v hv).higher signs_base (by omega)) h⟩

variable {v : Law} {W : TestRows (GridIx n) (m+1) r}
  {y : ℝ → Tensor (m+1+2) (GridIx n)}

theorem certified.accept (c : certified B E W) (hv : Control v) (a : quiet W signs B.U.grid v y)
    (hy : y 0 ≠ 0) : ∃ p x z, B.Accepted E v p x z := by
  obtain ⟨u,b,e⟩ := a.point B.U.grid_aff hv hy (good c.2 hv) signs_base signs_sq
  have h : restored B E u := c.1.2 u b (by simpa [B.U.grid_aff.start hv,translate_start] using e _ le_rfl)
  obtain ⟨x,z,hx,he,hz⟩ := B.U.fly hv (px u) (pz u)
  have eq : u = showAt (x 0) (z 0) (ph u) := by rw [he,hz]; exact h.1
  refine ⟨ph u,x,z,h.2.2.1,hx,by rw [he,hz]; exact h.2.1,?_⟩
  intro t ht hw
  have r : translate (Pencil.evolve B.U.grid v t) u = showAt (x t) (z t) ((ph u).move t) :=
    (congrArg (translate (Pencil.evolve B.U.grid v t)) eq).trans (hx.show_eq hv ht _)
  have d := c.1.2 _ (by rw [r,show_base]) (e _ ht)
  rw [r,restored,ph_show,px_show] at d
  exact d.2.2.2 hw

end SwitchingUES.Supplement.Lift
