import CriticalEmbedding.Coefficients.PrimitiveSheetCoordinates
import CriticalEmbedding.Coefficients.CostalkVertexOperators
import CriticalEmbedding.Coefficients.NormalSlicePatches

/-! The pointwise costalk-calibrated operator on a complete split
normal rectangle has the same induced map as its geometrically
oriented integral normal product. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.CalibratedRectangleHomology

open Set Filter Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch ResidualPatchOrientation IntegralOrientationCover OriginalNormalProductComparison
  SignedNormalChainComparison SingularSubdivision.Realization SignedSingular NormalChains
  LocalRelativeHomology SingularChainComparison NormalProductHomology NormalCycleTruncation

open scoped Classical Topology Simplicial

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {F : V → Y} {a : V} {O : Set V}
  (H : ResidualCoordinates F a O) (G : Set V) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
  (i : RadiusPair H) {P : TopPair.{0}} (R : originalPair H G i.s i.r ≅ P)
  {X : TopCat.{0}} (τ : X ⟶ X) (round : τ ≫ τ=𝟙 X) (free : ∀ x,τ x≠x)
  (c : ℕ) (pos : 0<c) (b : Module.Basis (Fin c) ℝ Y)
local notation "B" => TopCat.of (Base (F := F) (a := a) i.s)
local notation "E" => CategoryTheory.Functor.mapIso (integral c) R.symm ≪≫ fullIso H G good i.s i.r i.hs i.hr i.box c
local notation "ν" => SignedNormalCharts.normalRead Y pos b
local notation "num" => AddEquiv.trans (NormalOrientationClass.underlyingGroup E) ν

variable (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet) (de : ∀ x,e (τ x)=((e x).1,flip (e x).2))
  (v : X → Group P c) (prim : ∀ x,∃ r : Group P c ≃+ ℤ,r (v x)=1)
  (co : Continuous fun x : X => ((NormalOrientationClass.underlyingGroup
    ((integral c).mapIso R.symm ≪≫ fullIso H G good i.s i.r i.hs i.hr i.box c)).trans
      (SignedNormalCharts.normalRead Y pos b)) (v x))
  (odd : ∀ x,v (τ x)= -v x)

include prim co in
def readSheet : C(X,Sheet) :=
  ⟨fun x => primEquiv num (⟨v x,prim x⟩ : Primitive (Group P c)),co.subtype_mk _⟩

local notation "χ" => readSheet H G good i R c pos b v prim co
local notation "π" => (TopCat.ofHom (⟨fun x => Prod.fst (e x),continuous_fst.comp e.continuous⟩ : C(X,B)))

include odd in
theorem readSheet_flip (x : X) : χ (τ x)=flip (χ x) := by
  apply Subtype.ext
  change num (v (τ x))= -(num (v x))
  exact (congrArg num (odd x)).trans ((num).map_neg (v x))

local notation "anti" => readSheet_flip H G good i R τ c pos b v prim co odd
local notation "fix" => (fun x : X => by
  change (e (τ x)).1 = (e x).1
  rw [de])
local notation "dim" => (show Module.finrank ℝ Y=c by simpa using Module.finrank_eq_card_basis b)
local notation "prod₀" => original H G good τ π χ fix anti c pos dim ((AddEquiv.symm ν) 1) i.hr i.box

include round free de in
/-- Compare the given operator, with its actual values in the original
pair, to the true normal product after realizing the coordinate chart. -/
def compare (A : Operator τ c P)
    (ev : ∀ σ : Simplex X 0,classOf P c (atVertex A σ)=v (CostalkFlagProducts.vertexPoint σ)) :
    Comparison A (move R.hom prod₀) := by
  apply of_classes _ _ round free
  · intro σ
    rw [ev,move_vertex]
    apply (num).injective
    let w := CostalkFlagProducts.vertexPoint σ
    let z : Group (originalPair H G i.s i.r) c := classOf _ c (atVertex prod₀ σ)
    have cancel : (integral c).map R.inv ((integral c).map R.hom z)=z :=
      (NormalOrientationClass.underlyingGroup ((integral c).mapIso R)).symm_apply_apply z
    have normal : (fullIso H G good i.s i.r i.hs i.hr i.box c).hom z =
        LocalSignedNormalProduct.weight χ σ • (ν).symm 1 := by
      rw [fullIso_hom]
      exact read_vertex H G good τ π χ fix anti c pos dim ((ν).symm 1) i.hr i.box σ
    change num (v w)=ν ((fullIso H G good i.s i.r i.hs i.hr i.box c).hom
      ((integral c).map R.inv ((integral c).map R.hom z)))
    rw [cancel,normal,map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one,Int.cast_id] <;> rfl
  · intro k
    exact IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim _ (by omega))
      ((integral (c+k+1)).mapIso R.symm ≪≫ fullIso H G good i.s i.r i.hs i.hr i.box (c+k+1))

include H G good i R round free pos b e de prim co odd in
theorem induced_isIso (A : Operator τ c P)
    (ev : ∀ σ : Simplex X 0,classOf P c (atVertex A σ)=v (CostalkFlagProducts.vertexPoint σ)) (k : ℕ) :
    IsIso (induced A k) := by
  let C : Comparison A (move R.hom prod₀) := compare H G good i R τ round free c pos b e de v prim co odd A ev
  let E' : X ≃ₜ B × Sheet := PrimitiveSheetCoordinates.calibrated e χ
  have calibrates (x : X) : E' x=(π x,χ x) :=
    PrimitiveSheetCoordinates.calibrated_read τ e de χ anti x
  haveI : IsIso (induced prod₀ k) :=
    SplitRoomHomology.split_rectangle_isIso τ H G good i.hs i.hr i.box π χ fix anti c pos b E' calibrates k
  have actual : induced A k = induced prod₀ k ≫ (integral (c+k)).map R.hom :=
    (homotopic_induced C k).trans (OriginalRectangleThom.induced_move R.hom prod₀ k)
  rw [actual]
  infer_instance

#print axioms readSheet
#print axioms readSheet_flip
#print axioms compare
#print axioms induced_isIso
end CriticalEmbedding.Coefficients.CalibratedRectangleHomology

