import CriticalEmbedding.Coefficients.NativeLinkedRoomLabels
import CriticalEmbedding.Coefficients.NativeMatchedSlicePrimitives
import CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
import CriticalEmbedding.Coefficients.PrimitiveSheetCoordinates

/-! The lifted zero stratum of a matched rectangle is a tangent ball
times the two sheets of the original orientation cover. The deck map
acts on the sheet coordinate alone. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

namespace MatchedEnergyRoom

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch IntegralOrientationCover

-- Identify the saturated marked pullback and its deck action before
-- inserting the analytic chart and the physical orientation cover.
open MarkedRectangleRestrictions in
private def linkedSheetChart {P Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : P → Y} {a : P} {O : Set P}
    (H : ResidualCoordinates F a O) (G : Set P)
    (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0) (i : RadiusPair H)
    {B D₀ I : Type} [TopologicalSpace B] [TopologicalSpace D₀]
    {L : B → Type} [∀ b,AddCommGroup (L b)]
    (S : Atlas (ι := I) L) (ν : C(D₀,B)) (j : I) (V : Set D₀)
    (sat : ∀ t∈V,ν t∈S.domain j)
    (base : {p : (neighborhood H i).val // p.val∉G} ≃ₜ ↥V) :
    {e : ↥(markedSet S j V ν) ≃ₜ Base (F := F) (a := a) i.s × Sheet //
      ∀ w, e (SignedSubspaceChains.deck (fullFlip S ν) (markedSet S j V ν)
        (MarkedRectangleRestrictions.invariant S j V ν) w) =
        ((e w).1,IntegralOrientationCover.flip (e w).2)} := by
  let b := base.symm.trans (SplitRoomHomology.zeroBase H G good i)
  let q := b.prodCongr (Homeomorph.refl Sheet)
  exact ⟨(PrimitiveSheetCoordinates.markedCoordinates S ν j V sat).trans q,
    fun w => congrArg q (PrimitiveSheetCoordinates.markedCoordinates_flip S ν j V sat w)⟩

end MatchedEnergyRoom

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Angles" => Torus (n/20)

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

private abbrev linkedModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedModelNorm linkedModelSpace linkedModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "except" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

open IntegralOrientationCover

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

-- Section-variable linting would traverse the full dependent types
-- of the same marked rectangle again for every physical declaration.
set_option linter.unusedSectionVars false

attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (l : FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
include l in
private abbrev sheetRoomOfLink : MatchedEnergyRoom (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames :=
  getM l

local notation "T" => sheetRoomOfLink (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "p₀" => MatchedEnergyRoom.center T
local notation "H₀" => MatchedEnergyRoom.physical T
local notation "a" => Subtype.val (Subtype.val p₀)
local notation "eS" => energyProductHemisphere R hR a
local notation "j₀" => EnergySliceProductCharts.Realization.target (MatchedEnergyRoom.boxes T)
local notation "N₀" => EnergySliceProductCharts.Realization.sourceBound (MatchedEnergyRoom.boxes T)
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p₀

private abbrev sheetRadius : RadiusPair (EnergySliceProductCharts.small H₀) :=
  carrier (EnergySliceProductCharts.small H₀) (EnergySliceProductCharts.big H₀) f₀ j₀ N₀

local notation "src" => sheetRadius (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "Bs" => ((neighborhood (EnergySliceProductCharts.small H₀) src).val : Set (EnergyTangentProduct (Subtype.val a)))
local notation "rS" => realized eS retainedZeroSet Bs
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "g₀" => ({v : EnergyTangentProduct (Subtype.val a) |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val a) v) 0 α)} :
  Set (EnergyTangentProduct (Subtype.val a)))

-- The carrier projects to a set of actual lifts. Give the projection
-- this type before using its subtype as an object of TopCat.
private abbrev linkedSheetSupport : Set (Atlas.PullbackTotal full ν) :=
  (smallN (getM l)).val.1

local notation "support₁" => linkedSheetSupport (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "Xloc" => TopCat.of ↥(support₁)
local notation "d₁" => SignedSubspaceChains.deck τ support₁ (smallN (getM l)).property
local notation "smallB" => EnergySliceProductCharts.smallRootBox (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR p₀ H₀ (MatchedEnergyRoom.first T) (MatchedEnergyRoom.second T) (MatchedEnergyRoom.boxes T)
local notation "tan" => (ResidualHomologyPatch.Base («F» := fun u : EnergyTangentProduct (Subtype.val a) =>
  RegularProjectionGerm.residual (EnergySliceProductCharts.germ H₀) (u,0)) («a» := 0) (RadiusPair.s src))
local notation "sat" => small_saturated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

private def linkedCoordinates :
    {e : Xloc ≃ₜ tan × Sheet // ∀ w : Xloc, e (d₁ w) = ((e w).1,IntegralOrientationCover.flip (e w).2)} :=
  linkedSheetChart (EnergySliceProductCharts.small H₀) g₀ (EnergySliceProductCharts.source_good H₀)
    src full ν (MatchedEnergyRoom.markChart T) locS sat smallB

local notation "coords" => linkedCoordinates (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

/-- The marked lift is the full tangent ball times the two orientation sheets. -/
def smallTangentSheet : Xloc ≃ₜ tan × Sheet :=
  (coords).val

local notation "chart" => smallTangentSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

theorem smallTangentSheet_flip (w : Xloc) : chart (d₁ w)=((chart w).1,IntegralOrientationCover.flip (chart w).2) :=
  (coords).property w

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.smallTangentSheet
#print axioms MatchedEnergyRoom.smallTangentSheet_flip
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
