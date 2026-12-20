import CriticalEmbedding.Coefficients.NativeMatchedTransfer
import CriticalEmbedding.Coefficients.NativeMatchedSlicePush
import CriticalEmbedding.Coefficients.MatchedRoomComparisons

/-! Apply the orientation coefficient to the actual lifted mark in the full parameter space. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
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

open MatchedRoomComparisons

open IntegralOrientationCover

-- Read the two generator records at the same target chart. Its coefficient
-- is additive and injective, so its signed integer value determines the class.
private theorem targetCoefficientFlip {B U : Type} [TopologicalSpace B] [TopologicalSpace U]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    (T : Atlas (ι := B) N) (a : B) (first second : N a)
    (e : U ≃ₜ T.Total) (z y : U) (neg : e z = T.deck (e y))
    (hz : (⟨T.proj (e z),(T.primitive (e z)).val⟩ : Σ t : B, N t) = ⟨a,first⟩)
    (hy : (⟨T.proj (e y),(T.primitive (e y)).val⟩ : Σ t : B, N t) = ⟨a,second⟩) :
    first = -second := by
  let generator : T.Total → (Σ t : B, N t) := fun u => ⟨T.proj u,(T.primitive u).val⟩
  have firstRecord : generator (T.deck (e y)) = ⟨a,first⟩ :=
    (congrArg generator neg).symm.trans hz
  let j := T.atPoint a
  let read : (Σ t : B, N t) → ℤ := fun u => T.read j u.1 u.2
  have deckRead : T.read j (T.proj (T.deck (e y))) (T.primitive (T.deck (e y))).val =
      -T.read j (T.proj (e y)) (T.primitive (e y)).val :=
    (congrArg (T.read j (T.proj (e y))) (T.deck_primitive (e y))).trans
      (map_neg (T.read j (T.proj (e y))) (T.primitive (e y)).val)
  apply (T.read j a).injective
  exact (congrArg read firstRecord).symm.trans
    (deckRead.trans ((congrArg Neg.neg (congrArg read hy)).trans (map_neg (T.read j a) second).symm))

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
private abbrev calibrationModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev calibrationModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev calibrationModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] calibrationModelNorm calibrationModelSpace calibrationModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality MarkedNormalFrameReading
open IncidenceOrientation hiding pull
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)

open IntegralOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom
set_option backward.isDefEq.respectTransparency true
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible]
  discriminantMark
  NativeOptionalFramesOn.mark_orientation_atlas
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm
-- Skip the expensive unused-section diagnostic on these dependent physical types.
set_option linter.unusedSectionVars false

local notation "X₂" => (Atlas.PullbackTotal full μ)

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
  (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "prim₂" => calibrationLargeClass (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

-- Evaluate the actual generator in its native fibers before comparing the
-- two continuous-map presentations of the same discriminant mark.
local notation "nativeLift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "nativeDeck" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "nativeRead" => fullEnergyPrimitive (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

private theorem nativeCoefficientSign (w : nativeLift) :
    nativeRead (nativeDeck w) = -nativeRead w :=
  targetCoefficientFlip (B := ↥Disc) (U := nativeLift)
    (N := fun t : ↥Disc => ↥(costalk trueGood t.val cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    S.atlas w.val.1 (nativeRead (nativeDeck w)) (nativeRead w)
    S.cover (nativeDeck w) w (S.minus w) (S.primitive (nativeDeck w)) (S.primitive w)

theorem fullPrimitive_flip (w : X₂) : prim₂ (υ w)= -prim₂ w :=
  nativeCoefficientSign (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w

end MatchedEnergyRoom

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
