import CriticalEmbedding.Coefficients.NestedDirectThomSquare
import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.NativeRetainedResolutionNodes
import CriticalEmbedding.Coefficients.FullEnergyNormalOperators

/-! Opaque propositional bridge between the large ambient space and good locus
of `NativeMatchedCalibration`'s `ReadingSquare` and those of
`FullEnergyNormalOperators`, proved once via `Set.ext` and `ContinuousMap.ext`
so downstream Thom comparison files never unfold the two presentations together. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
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

section AbstractBridgeHelpers
open CategoryTheory NestedNormalFlags NormalHomologyCostalk CostalkFlagProducts
  MatchedRoomEntryTransport NestedEvaluationVertices

private theorem topCat_of_subtype_eq {α : Type} [TopologicalSpace α] {S₁ S₂ : Set α} (hS : S₁ = S₂) :
    TopCat.of ↥S₁ = TopCat.of ↥S₂ := by
  subst hS; rfl

private theorem heq_preimage_subtype {α : Type} {S₁ S₂ U₁ U₂ : Set α}
    (hS : S₁ = S₂) (hU : U₁ = U₂) :
    HEq ((Subtype.val : ↥S₁ → α) ⁻¹' U₁) ((Subtype.val : ↥S₂ → α) ⁻¹' U₂) := by
  subst hS; subst hU; exact HEq.rfl

private theorem heq_compl_subtype {α : Type} {S₁ S₂ : Set α} (hS : S₁ = S₂)
    {G₁ : Set ↥S₁} {G₂ : Set ↥S₂} (hG : HEq G₁ G₂) :
    HEq (G₁ᶜ : Set ↥S₁) (G₂ᶜ : Set ↥S₂) := by
  subst hS; cases hG; exact HEq.rfl

private theorem heq_continuousMap_on_sets {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {S₁ S₂ : Set α} (hS : S₁ = S₂) {T₁ : Set ↥S₁} {T₂ : Set ↥S₂} (hT : HEq T₁ T₂)
    (f₁ : C(↥T₁, β)) (f₂ : C(↥T₂, β))
    (hfun : ∀ (x : ↥T₁) (y : ↥T₂), x.val.val = y.val.val → f₁ x = f₂ y) :
    HEq f₁ f₂ := by
  subst hS; cases hT
  exact heq_of_eq (ContinuousMap.ext fun x => hfun x x rfl)

private theorem heq_pullback_and_flip {α X I : Type} [TopologicalSpace α] [TopologicalSpace X]
    {L : I → Type} {gL : ∀ i, AddCommGroup (L i)}
    (atl : @IntegralOrientationCover.Atlas X I _ L gL)
    {S₁ S₂ : Set α} (hS : S₁ = S₂) {T₁ : Set ↥S₁} {T₂ : Set ↥S₂} (hT : HEq T₁ T₂)
    (m₁ : C(↥T₁, X)) (m₂ : C(↥T₂, X)) (hm : HEq m₁ m₂) :
    TopCat.of (IntegralOrientationCover.Atlas.PullbackTotal atl m₁) =
      TopCat.of (IntegralOrientationCover.Atlas.PullbackTotal atl m₂) ∧
    HEq (IntegralOrientationCover.fullFlip atl m₁) (IntegralOrientationCover.fullFlip atl m₂) := by
  subst hS; cases hT; cases hm
  exact ⟨rfl, HEq.rfl⟩

/-- Alias naming the `ReadingSquareBridge` type inferred directly from
the small `readA` and large `Calibrated` witnesses. -/
abbrev ReadingSquareBridgeFor {d₀ : ReadingSquare} (_ : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    {W : Type} {hW : Preorder W}
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (_ : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb Eb) :=
  ReadingSquareBridge d₀ Y₂ Q₂ υ₂ H₂ q₂ v₂

/-- Alias naming the `HEq` between the resolution-side carrier `B₁` and
the calibrated-side carrier `B₂`. -/
abbrev CarrierBridgeFor {d₀ : ReadingSquare} (_ : d₀.readA)
    {Y₂ Q₂ : TopCat.{0}} {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂}
    {q₂ : Y₂ ⟶ Q₂} {v₂ : (y : Y₂) → costalk H₂ (q₂ y) d₀.k}
    {W : Type} {hW : Preorder W}
    (B₁ : @OrderHom W (Carrier d₀.υ d₀.Q) hW _)
    {B₂ : @OrderHom W (Carrier υ₂ Q₂) hW _}
    {nb : ∀ w (y : (B₂ w).val.1), (B₂ w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B₂ w).val.1 (B₂ w).property) d₀.k (region υ₂ H₂ (B₂ w))}
    (_ : Calibrated υ₂ H₂ q₂ d₀.k v₂ B₂ nb Eb) : Prop :=
  HEq B₁ B₂

end AbstractBridgeHelpers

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
private abbrev fullBridgeModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev fullBridgeModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev fullBridgeModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] fullBridgeModelNorm fullBridgeModelSpace fullBridgeModelFinite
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
local notation "remaining₂" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood" => rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood₂" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "trueGood₂" => normalRoomRestriction (X := Sphere × Pol) remaining₂ ambientGood₂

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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "μ₂" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle
  MatchedRoomEntryTransport.ReadingSquare.packetA
  MatchedRoomEntryTransport.ReadingSquare.systemA
  discriminantMark mark_continuous energyMarkGraph_closed
  NativeOptionalFramesOn.mark_orientation_atlas
  fullEnergyCarrierFoot fullEnergyPrimitive
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "fullN" => normalRoomCarrier (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "readsS" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "cal₂" => fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

private theorem fullRoom_hRem : remaining = remaining₂ :=
  Set.ext fun _ => Iff.rfl

private theorem fullRoom_hAmb : ambientGood = ambientGood₂ :=
  Set.ext fun _ => Iff.rfl

private theorem fullRoom_hQ : TopCat.of ↥remaining = TopCat.of ↥remaining₂ :=
  topCat_of_subtype_eq (fullRoom_hRem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)

private theorem fullRoom_hH : HEq trueGood trueGood₂ := by
  unfold normalRoomRestriction
  exact heq_preimage_subtype
    (fullRoom_hRem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (fullRoom_hAmb (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)

private theorem fullRoom_hDisc :
    HEq ((trueGood)ᶜ : Set ↥remaining) (normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) :=
  heq_compl_subtype
    (fullRoom_hRem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (fullRoom_hH (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)

private theorem fullRoom_hMark : HEq μ μ₂ := by
  let canonical := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
  exact heq_continuousMap_on_sets
    (fullRoom_hRem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (fullRoom_hDisc (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    μ μ₂ fun x₀ y₀ hxy => by
      have hx := mark_is_root (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c R canonical x₀
      rw [hxy] at hx
      exact mark_unique (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c R canonical y₀ (μ x₀) hx

private theorem fullRoom_hY_and_hυ :
    TopCat.of (Atlas.PullbackTotal full μ) =
      TopCat.of (normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames) ∧
    HEq (fullFlip full μ)
      (normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames) :=
  heq_pullback_and_flip full
    (fullRoom_hRem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (fullRoom_hDisc (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    μ μ₂
    (fullRoom_hMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)

private theorem fullRoom_hq :
    HEq
      (calibrationLargeFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
      (normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames) :=
  HEq.rfl

private theorem fullRoom_hv :
    HEq
      (calibrationLargeClass (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
      (fullEnergyPrimitive (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S) :=
  HEq.rfl

include S in
/-- Opaque bridge identifying the large side of `installedReadingSquare`
with the calibrated full-room space of `FullEnergyNormalOperators`. -/
def fullRoomBridge : ReadingSquareBridgeFor readsS cal₂ where
  hY := (fullRoom_hY_and_hυ (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames).1
  hQ := fullRoom_hQ (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
  hυ := (fullRoom_hY_and_hυ (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames).2
  hH := fullRoom_hH (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
  hq := fullRoom_hq (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
  hv := fullRoom_hv (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

/-- Opaque identification between `normalRoomCarrier` on the resolution
side and on the calibrated side. -/
theorem fullRoomCarrierBridge : CarrierBridgeFor readsS fullN cal₂ :=
  HEq.rfl

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
