import CriticalEmbedding.Coefficients.NativeLinkedRetainedComparison

/-! The original Thom comparison uses the saturated small rectangles and
the full all-polynomial rectangles. Both augmentations begin with the
same marked chains and the comparison is the true retained inclusion. -/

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

section AbstractPackagedHomotopy
open CategoryTheory NestedEvaluationVertices MatchedNormalCarriers

/-- Packaged chain homotopy between the small and large Thom maps on
the common linked resolution. -/
structure PackagedThomHomotopy (P : SmallSidePackage) (R : ResolutionPackage) (Q : LargeSidePackage) where
  dom : ChainComplex SingularChainComparison.IntMod ℕ
  cod : ChainComplex SingularChainComparison.IntMod ℕ
  leftMap : dom ⟶ cod
  rightMap : dom ⟶ cod
  homotopy : _root_.Homotopy leftMap rightMap

private def packagedHomotopyOf (P : SmallSidePackage) (R : ResolutionPackage) (Q : LargeSidePackage)
    (K₁ : SmallResLink P R) (K₂ : ResLargeLink P R Q) :
    PackagedThomHomotopy P R Q := by
  rcases P with ⟨d₀, readsA, L, hL, r, offA⟩
  rcases R with ⟨X₁, Y₁, P₁, Q₁, τ₁, υ₁, φ₁, L', hL', W', hW', N, A, B₁, s, srcA, comm₁, dst, comm₂, big, sameArea, bound, hsIso, hlIso⟩
  rcases Q with ⟨Y₂, Q₂, υ₂, H₂, q₂, c, v₂, W, hW, B₂, nb, Eb, rightReads, involB, freeB, edgeB, offB⟩
  have hX := K₁.hX; have hY₁ := K₁.hY; have hP₁ := K₁.hP; have hQ₁ := K₁.hQ
  have hτ₁ := K₁.hτ; have hυ₁ := K₁.hυ; have hφ₁ := K₁.hφ
  have hL_eq := K₁.hL; have hPreL := K₁.hPreL; have hA := K₁.hA; have largeInN := K₁.largeInN
  have hc := K₂.hc; have hY₂ := K₂.hY; have hQ₂ := K₂.hQ; have hυ₂ := K₂.hυ
  have hH := K₂.hH; have hq := K₂.hq; have hv := K₂.hv
  have hW_eq := K₂.hW; have hPreW := K₂.hPreW; have hB := K₂.hB
  dsimp only [SmallSidePackage.smallCarrier] at hA
  cases hX; cases hY₁; cases hP₁; cases hQ₁; cases hL_eq; cases hW_eq; cases hc
  cases hτ₁; cases hυ₁; cases hφ₁; cases hPreL; cases hPreW
  letI := hL; letI := hW
  have hAeq : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r = A := eq_of_heq hA
  cases hAeq
  exact ⟨_, _, _, _, directElectedThomSquareOfBridged readsA ⟨hY₂, hQ₂, hυ₂, hH, hq, hv⟩
    r s hB rightReads involB freeB N srcA dst
    (fun i q hq => largeInN i i HEq.rfl q q HEq.rfl hq) big sameArea edgeB offA offB⟩

end AbstractPackagedHomotopy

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
private abbrev thomComparisonModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev thomComparisonModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev thomComparisonModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] thomComparisonModelNorm thomComparisonModelSpace thomComparisonModelFinite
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
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk IntegralOrientationCover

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

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] linkedSmallPackage linkedResolutionPackage linkedLargePackage
  SmallSidePackage.thomMap LargeSidePackage.thomMap SmallSidePackage.ambientPair

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "smPkg" => linkedSmallPackage (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "resPkg" => linkedResolutionPackage (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "lgPkg" => linkedLargePackage (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

include S in
def saturated_chain_homotopy :=
  packagedHomotopyOf smPkg resPkg lgPkg
    (linkedSmallResLink (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (linkedResLargeLink (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)

export RetainedResolution (mixed_resolution_augmentation small_resolution_isIso
  marked_inclusion_isIso large_resolution_isIso)

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
