import CriticalEmbedding.Coefficients.NativeLinkedEvaluationData
import CriticalEmbedding.Coefficients.NativeLinkedActualPair

/-! Compare the two global evaluations on the zero-polynomial resolution.
The pair map on the small side is the actual inclusion of the retained
zero locus into the retained full space. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CategoryTheory Set Function Filter Manifold Module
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

section AbstractLinkedSquare
open NestedEvaluationVertices

private theorem homology_at_of_agrees {I J W : Type} [Preorder I] [Preorder J] [Preorder W]
    {d : LinkedCalibration I J W} (e : d.Evaluations)
    (i : TopPair.ofSubset (X := d.P) d.U ⟶ TopPair.ofSubset (X := d.M) d.G)
    (eq : d.ambient = i) (k : ℕ) (h : e.agrees k) : e.agreesOn i k :=
  linkedEvaluationHomology (c := d.c) d.ambient i eq d.toSmall e.smallMap d.toLarge e.largeMap k h

end AbstractLinkedSquare

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)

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
private abbrev linkedEvalModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedEvalModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedEvalModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedEvalModelNorm linkedEvalModelSpace linkedEvalModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))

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

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle
  discriminantMark
  NativeOptionalFramesOn.mark_orientation_atlas
  fullEnergyPrimitive
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm
  linkedEvaluations

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "wire" => linkedCalibration (f:=f) (lo:=lo) (hi:=hi) (code:=code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "both" => linkedEvaluations (f:=f) (lo:=lo) (hi:=hi) (code:=code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

section LinkedEvalComparison
attribute [local irreducible] linkedCalibration

include S in
/-- Both compositions start on the same resolution and end on the
full parameter pair. -/
def linked_chain_homotopy := (both).comparison

theorem linked_homology_square (k : ℕ) : (both).agrees k := (both).homology k

end LinkedEvalComparison

/-- The resulting equality uses the original retained-pair arrow. -/
theorem original_linked_square (k : ℕ) :
    (both).agreesOn (retainedSubsetPairArrow (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
      (lo:=lo) (hi:=hi) (f:=f) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c R) k :=
  homology_at_of_agrees (both)
    (retainedSubsetPairArrow (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
      (lo:=lo) (hi:=hi) (f:=f) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (evaluationPairEq (wire).ambient
      (retainedSubsetPairArrow (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
        (lo:=lo) (hi:=hi) (f:=f) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
      (TopCat.ext fun _ => rfl)) k
    (linked_homology_square (f:=f) (lo:=lo) (hi:=hi) (code:=code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S k)

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
