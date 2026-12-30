module

public import SwitchingSupplement.Proof.Faces
public import SwitchingSupplement.Proof.Scalar

/-! The scalar family with one mode for each selected supporting form. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace SwitchingUES.Supplement.Faces


variable {p m : ℕ} {P Z : Set (Point p)}
    {R : Type} [Field R] [Algebra R ℝ]

def overReal (f : Aff p R) : Aff p ℝ :=
  ⟨algebraMap R ℝ f.bias,fun i => algebraMap R ℝ (f.slope i)⟩

theorem real_eval (f : Aff p R) (s : Point p) : (overReal f).eval s = f.eval s := by
  simp [overReal,Aff.eval]

def scalarTable (f : Fin m → Aff p R) : Table p m 1 ℝ :=
  fun i => Matrix.of fun _ _ => overReal (f i)

theorem scalar_entry (f : Fin m → Aff p R) (s : Point p) (i : Fin m) (j k : Fin 1) :
    atPoint (scalarTable f) s i j k = (f i).eval s := real_eval _ _

theorem scalar_rational (f : Fin m → Aff p ℚ) : RationalTable (scalarTable f) := by
  refine ⟨fun i => Matrix.of fun _ _ => f i,fun s => ?_⟩
  funext i
  ext j k
  exact scalar_entry f s i j k

theorem from_exposing (hP : Polytope P) {F : Finset (Aff p R)} (hF : Exposing P Z F)
    (hr : ∀ m, ∀ f : Fin m → Aff p R, RationalPolytope P → RationalTable (scalarTable f)) :
    FaceRealization P Z := by
  classical
  let m := Fintype.card ↥F
  let e : Fin m ≃ ↥F := (Fintype.equivFin _).symm
  let f : Fin m → Aff p R := fun i => (e i).val
  let A := scalarTable f
  let : Nonempty ↥F := hF.1.to_subtype
  have hm : 0 < m := Fintype.card_pos
  let : NeZero m := ⟨hm.ne'⟩
  have neg (s : Point p) (hs : s ∈ P) (i : Fin m) : atPoint A s i 0 0 ≤ 0 := by
    rw [show A = scalarTable f from rfl,scalar_entry]
    exact hF.2.1 _ (e i).property s hs
  obtain ⟨k,hk,⟨v⟩⟩ := hP.index hm
  let : NeZero k := ⟨hk.ne'⟩
  have hd : scalarNorm.Contractive (vertexList A v) :=
    scalar_contractive fun i => neg _ (extremePoints_subset (v i).1.property) _
  refine ⟨m,1,hm,by decide,A,?_,hr m f,⟨fun s => growth (atPoint A s),fun _ _ => has_growth _,?_⟩,
    k,hk,v,⟨_,has_growth _,hd.nonpositive⟩,scalarNorm.len,quadratic_norm _,hd,
    fun s hs => scalar_contractive (neg s hs)⟩
  · intro i s _ t _
    simpa using Matrix.rank_le_card_width (atPoint A s i - atPoint A t i)
  ext s
  rw [hF.2.2]
  refine and_congr_right fun hs => ?_
  rw [scalar_zero (neg s hs)]
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨e.symm ⟨g,hg⟩,?_⟩
    simpa only [A,scalar_entry,f,Equiv.apply_symm_apply] using he
  rintro ⟨i,hi⟩
  exact ⟨f i,(e i).property,(scalar_entry f s i 0 0).symm.trans hi⟩

theorem realize (hP : Polytope P) (hZ : FaceUnion P Z) : FaceRealization P Z := by
  by_cases hr : RationalPolytope P
  · obtain ⟨_,hJ⟩ := describe_rat hP hr
    obtain ⟨_,hF⟩ := expose hJ (along_of_faces hZ)
    exact from_exposing hP hF fun _ f _ => scalar_rational f
  obtain ⟨_,hJ⟩ := describe_real hP
  obtain ⟨_,hF⟩ := expose hJ (along_of_faces hZ)
  exact from_exposing hP hF fun _ _ e => (hr e).elim

end SwitchingUES.Supplement.Faces
