module

public import SwitchingSupplement.Proof.Layer
public import SwitchingSupplement.Proof.DampingEnergy
public import SwitchingSupplement.Proof.ColumnEnergy
public import SwitchingSupplement.Proof.PlaneBody

/-! Form the actual rational tables of both constructions. Numbering is arbitrary, so the same proof applies to the effective enumeration of coordinates. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Dynamics


open Pencils

variable {p n : ℕ} {I O : Type} [Fintype I] [Fintype O]

def FamilyRows (D : Point p → FieldOp I) :=
  ∀ i, Layer (fun s v x => D s v x i)

def family (e : I ≃ Fin n) (D : Point p → FieldOp I) (s : Point p) (j : Fin 2) :=
  matrix e (D s) (ends j)

variable {D : Point p → FieldOp I} (e : I ≃ Fin n) (h : FamilyRows D)

def fabricate (hn : 0 < n) (h : FamilyRows D) : Pair p where
  order := n
  positive := hn
  first := Matrix.of fun i j => ((h (e.symm i)).entries (e.symm j)).1.choose
  second := Matrix.of fun i j => ((h (e.symm i)).entries (e.symm j)).2.choose

theorem fabricated (hn : 0 < n) (s : Point p) :
    (fabricate e hn h).eval s = family e D s := by
  funext j
  ext i k
  fin_cases j
  · exact ((h (e.symm i)).entries (e.symm k)).1.choose_spec s
  exact ((h (e.symm i)).entries (e.symm k)).2.choose_spec s

omit [Fintype I] in
theorem entry (s : Point p) (i j : I) (k : Fin 2) :
    family e D s k (e i) (e j) = D s (ends k) (pin j) i := by
  simp [family,matrix]

include h in
theorem represents (s : Point p) : Represents e (family e D s) (D s) := by
  intro v x
  have m : mix (family e D s) v = matrix e (D s) v := by
    ext i j
    exact ((h (e.symm i)).interp s v (pin (e.symm j))).symm
  rw [m]
  ext i
  change (∑ j, matrix e (D s) v (e i) j * x j) = _
  rw [← e.sum_comp]
  simp only [matrix,Matrix.of_apply,Equiv.symm_apply_apply]
  exact ((h i).basis s v _).symm

theorem table_rep (hn : 0 < n) (s : Point p) :
    Represents e ((fabricate e hn h).eval s) (D s) :=
  (fabricated e h hn s).symm ▸ represents e h s

structure Pattern (S : Point p → Body I O) : Prop where
  free : FamilyRows (fun s => (S s).K)
  row : ∀ o, Layer (fun s v => (S s).C v o)

open Tag

theorem turn (v : ℝ) (q : ℚ) (a : ℝ) : 2*v*q*a = v * ((↑(2*q:ℚ):ℝ)*a) := by
  push_cast; ring

theorem Pattern.tag {S : Point p → Body I O} (h : Pattern S) (ω : Z O → ℚ) :
    FamilyRows (fun s => damped (S s) ω) := by
  have spin (j : Z O) (i : Full I O) :
      Layer (fun (_ : Point p) v (x : Vec (Full I O)) => (2*v*ω j) * x i) :=
    (Layer.slope (Form.mul (2*ω j) (.get i))).congr fun _ v x => (turn v _ _).symm
  rintro (i|⟨⟩|⟨⟩|⟨j,_|_⟩)
  · exact ((h.free i).restrict orig).sub
      (Layer.sum (a := fun o s v x => (S s).C v o (pin i)*x (g (site o)))
        (fun o => (h.row o).transpose i (g (site o))))
  · exact (Layer.get (g anchor)).neg
  · exact (Layer.get hub).neg.sub (Layer.const (Form.mul (σ O)
      (Form.sum _ (u := fun j x => x (f j)) (fun _ _ => .get _))))
  · exact ((Layer.const (Form.mul (σ O) (.get hub))).sub (.get (f j))).add (spin j (g j))
  have r : Layer (fun s v => Tag.row (S s) v j) := by
    rcases j with _|_|o
    · exact .zero
    · exact .get aux
    exact (h.row o).restrict orig
  exact (r.sub (.get (g j))).sub (spin j (f j))

variable {J : Type} [Fintype J] (S : Detector p I J O)

omit [Fintype O] in
theorem plane_pattern : Pattern (Plane.body S) := by
  refine ⟨fun i => Layer.ordinary (S.pencil i),?_⟩
  rintro (o|l)
  · exact Layer.const (S.ratC o)
  exact ((Layer.slope (S.ratD l)).sub (Layer.site l S.rat₀)).congr fun _ _ _ => by
    simp only [Plane.body,Sum.elim_inr]; ring

open Column

omit [Fintype O] in
theorem column_pattern (ξ : ℚ) : Pattern (body S ξ) := by
  refine ⟨?_,fun o => Layer.const ((rational S ξ o).comp (u := warp S ξ) (rat_warp S ξ))⟩
  rintro ((i|j|⟨⟩)|⟨l,i|i|j|⟨⟩|b⟩)
  · exact Layer.ordinary ((S.pencil i).restrict tx)
  · exact Layer.ordinary (S.U.aff_drive px zx j)
  · exact Layer.ordinary ((S.U.aff_obs px).neg.add (.slope
      (Form.sum _ (u := fun i w => w (rr i false)) (fun _ _ => .get _))))
  · exact Layer.ordinary ((S.pencil i).restrict (ty l))
  · exact Layer.ordinary ((S.pencil i).restrict (th l))
  · exact Layer.ordinary (S.U.aff_drive (py l) (zy l) j)
  · exact Layer.ordinary ((S.U.aff_obs (py l)).neg.add (.slope (.get (rr l false))))
  have t : Layer (fun (_ : Point p) _ (x : Vec (Column.Space p I J)) =>
      spin (S.freq l) (x ∘ rr l) b) := Layer.const ((Column.rot _ _).restrict (rr l))
  cases b
  · have a : Layer (fun (s : Point p) v (x : Vec (Column.Space p I J)) =>
        κ ξ s l * v * x zx) :=
      ((Layer.slope (.get zx)).add (Layer.site l (.mul ξ (.get zx)))).congr fun _ _ _ => by
        unfold κ; ring
    exact t.sub ((Layer.slope (.get (zy l))).add a)
  exact t.sub .zero

end SwitchingUES.Supplement.Dynamics
