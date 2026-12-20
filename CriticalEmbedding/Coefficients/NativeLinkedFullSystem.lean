import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.NestedEvaluationNaturality
import CriticalEmbedding.Coefficients.NestedEvaluationVertices

/-! The already calibrated full normal-energy operator, viewed as a
flag system.  This construction is independent of the proof on the
matched slice; in particular it does not import that calibration. -/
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

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization
  NestedEvaluationVertices SignedNormalTotalHomotopy

open NormalHomologyCostalk Filter
open scoped Topology

/-- Infer the original room operator from the existing calibration.
It is definitionally that operator, not a newly elected section. -/
private abbrev linkedFullOperatorOf {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (_ok : Calibrated τ «G» foot c ν N nbd op) := op

private def linkedFullSystemOf {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (_ok : Calibrated τ «G» foot c ν N nbd op)
    (sq : ∀ x, τ (τ x) = x) (fr : ∀ x, τ x ≠ x)
    (rs : ∀ (i j : I) (ij : i ≤ j), Comparison (upperEdge τ «G» N op ij) (lowerEdge τ «G» N op ij))
    (off : ∀ i (k : ℕ), c < k → IsZero (NormalChains.Group (region τ «G» (N i)) k)) :
    NestedFlagHomotopies.System τ «G» N c :=
  NestedFlagTransport.elected τ «G» N sq fr op rs off

private abbrev linkedFullVertexStmt {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (_ok : Calibrated τ «G» foot c ν N nbd op)
    (sys : NestedFlagHomotopies.System τ «G» N c) : Prop :=
  ∀ (k : ℕ) (v : Flag I 0), sys.value 0 k (c + k) rfl v = ModuleCat.ofHom ((op (v 0)).value k)

private theorem linkedFullSystemOf_vertex {X P : TopCat.{0}} {τ : X ⟶ X} {«G» : Set P}
    {foot : X ⟶ P} {c : ℕ} {ν : (x : X) → costalk «G» (foot x) c}
    {I : Type} [Preorder I] {N : I →o Carrier τ P}
    {nbd : ∀ i (x : (N i).val.1), (N i).val.2 ∈ 𝓝 (foot x.val)}
    {op : ∀ i : I, Operator (SignedSubspaceChains.deck τ (N i).val.1 (N i).property) c (region τ «G» (N i))}
    (ok : Calibrated τ «G» foot c ν N nbd op)
    (sq : ∀ x, τ (τ x) = x) (fr : ∀ x, τ x ≠ x)
    (rs : ∀ (i j : I) (ij : i ≤ j), Comparison (upperEdge τ «G» N op ij) (lowerEdge τ «G» N op ij))
    (off : ∀ i (k : ℕ), c < k → IsZero (NormalChains.Group (region τ «G» (N i)) k)) :
    linkedFullVertexStmt ok (linkedFullSystemOf ok sq fr rs off) :=
  NestedFlagTransport.elected_vertex τ «G» N sq fr op rs off
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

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
private abbrev linkedOperatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedOperatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedOperatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedOperatorModelNorm linkedOperatorModelSpace linkedOperatorModelFinite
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
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)

open IntegralOrientationCover
local notation "cDim" => (n+1-n/20)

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
open MarkedRectangleRestrictions NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "full" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "υ" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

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

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "X₂" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
variable (P₀ : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullN" => normalRoomCarrier (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
-- The full operator is indexed by the very same projected carrier
-- as the full flag system and its calibrated vertex readings.
include S in
abbrev linkedFullOperator := linkedFullOperatorOf
  (fullRoom_calibrated (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)

local notation "ent₂" => linkedFullOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "cal₂" => fullRoom_calibrated (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
include S in
def linkedFullSystem := linkedFullSystemOf cal₂
  (fullFlip_squared full μ) (fullFlip_free full μ) rs₂ off₂

local notation "sys₂" => linkedFullSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

include S in
theorem linked_full_vertex : linkedFullVertexStmt cal₂ sys₂ :=
  linkedFullSystemOf_vertex cal₂
    (fullFlip_squared full μ) (fullFlip_free full μ) rs₂ off₂

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
