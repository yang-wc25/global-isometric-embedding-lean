import CriticalEmbedding.Coefficients.NativeLinkedVertex
import CriticalEmbedding.Coefficients.NativeLinkedFullSystem
import CriticalEmbedding.Coefficients.NestedLinkedEvaluation
import CriticalEmbedding.Coefficients.NestedLinkedHomology

/-! Construct the paired linked evaluation data (`linkedEvaluations`) from the
calibrated small and full normal-chain systems. -/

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

private theorem smallSystem_first {d₀ : MatchedRoomEntryTransport.ReadingSquare}
    (_ : d₀.readA) (k : ℕ) (v : NestedNormalFlags.Flag d₀.labels 0) :
    d₀.systemA.value 0 k (d₀.k + k) rfl v = ModuleCat.ofHom ((d₀.packetA.val (v 0)).value k) :=
  rfl

section AbstractLinkedEvaluations
open CategoryTheory.Limits NestedNormalFlags NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  NormalThomCoverCone CostalkFlagProducts MatchedNormalCarriers MatchedRoomEntryTransport
  NestedEvaluationVertices

private def transportLargeSystem {d₀ : ReadingSquare}
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → NormalHomologyCostalk.costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {W : Type} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    (large : NestedFlagHomotopies.System υ₂ H₂ B₂ d₀.k) :
    letI := hW
    NestedFlagHomotopies.System d₀.υ d₀.H B₁ d₀.k := by
  letI := hW
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  exact large

private def evaluationsOfBridged {d₀ : ReadingSquare}
    (hSmall : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → NormalHomologyCostalk.costalk H₂ (q₂ y) d₀.k}
    (br : ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    (hB : HEq B₁ B₂)
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {right : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (rightReads : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb right)
    (r : @OrderHom L d₀.labels hL _) (s : @OrderHom L W hL hW)
    (sends : ∀ l, MapsTo d₀.φ (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1 (B₁ (s l)).val.1)
    (largeInB : ∀ l, (largeNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 ⊆ (B₁ (s l)).val.2)
    (off : ∀ w (j : ℕ), d₀.k < j → IsZero (NormalChains.Group (region υ₂ H₂ (B₂ w)) j))
    (small : NestedFlagHomotopies.System d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms) d₀.k)
    (large : NestedFlagHomotopies.System υ₂ H₂ B₂ d₀.k)
    (va : ∀ k (v : Flag d₀.labels 0), small.value 0 k (d₀.k + k) rfl v = ModuleCat.ofHom ((d₀.packetA.val (v 0)).value k))
    (vb : ∀ k (v : Flag W 0), large.value 0 k (d₀.k + k) rfl v = ModuleCat.ofHom ((right (v 0)).value k)) :
    letI := hL
    letI := hW
    (linkedCalibrationOfBridged hSmall br hB rightReads r s sends largeInB off).Evaluations := by
  letI := hL
  letI := hW
  refine ⟨small, transportLargeSystem br hB large, va, ?_⟩
  rcases br with ⟨rfl, rfl, hυ, hH, hq, hv⟩
  cases hυ; cases hH; cases hq; cases hv; cases hB
  have hL_eq : transportLargeSystem (⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ :
      ReadingSquareBridge d₀ d₀.Y d₀.Q d₀.υ d₀.H d₀.q d₀.v) (HEq.rfl : HEq B₁ B₁) large = large := rfl
  rw [hL_eq, transportRightOperator_rfl]
  exact vb

end AbstractLinkedEvaluations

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
private abbrev linkedEvalDataModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedEvalDataModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedEvalDataModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedEvalDataModelNorm linkedEvalDataModelSpace linkedEvalDataModelFinite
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
  MatchedRoomEntryTransport.ReadingSquare.packetA
  MatchedRoomEntryTransport.ReadingSquare.systemA
  NestedFlagTransport.elected linkedFullSystem
  linkedCalibrationOfBridged
  discriminantMark
  NativeOptionalFramesOn.mark_orientation_atlas
  fullEnergyPrimitive
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "sys₁" => calibratedSmallSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "sys₂" => linkedFullSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "wire" => linkedCalibration (f:=f) (lo:=lo) (hi:=hi) (code:=code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

include S in
/-- The paired filtrations use the two previously calibrated entries at
each vertex, with the full parameter neighborhood of the chosen link. -/
def linkedEvaluations : LinkedCalibration.Evaluations (wire) :=
  evaluationsOfBridged
    (small_reads (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (fullRoomBridge (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (fullRoomCarrierBridge (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (toMatched (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (toFullRoom (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (evaluationSends (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fun l => l.property.1)
    (fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    sys₁ sys₂
    (fun k v => by
      unfold calibratedSmallSystem
      exact smallSystem_first (small_reads (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S) k v)
    (linked_full_vertex (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
