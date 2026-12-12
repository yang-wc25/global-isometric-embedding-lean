import CriticalEmbedding.Coefficients.NativeRelativeHurewiczStep
import CriticalEmbedding.Coefficients.NativeGoodRelativeRange
import CriticalEmbedding.Coefficients.NativeGoodPairSequence
import CriticalEmbedding.Coefficients.GoodFiberSimpleConnectivity

/-! # High connectivity in the actual prescribed-energy good fiber

All maps have the same original held rows, positive pulse, angle torus,
normal fiber, polynomial samples, and individual energy radii. The
comparison of the original deleted pairs is the remaining homological
input. The range below it comes from disk avoidance on these same fibers. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private abbrev pathRange {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
    (d : ℕ) (L : Set (X × P)) : Prop :=
  let T : Set ↥L := {q | q.val.2 = 0}
  RelativeDiskContractions d T ∧ ∀ endpoint : L, SphereNullhomotopies d (PathFiber T endpoint)

private theorem pathSpheresFromComparison {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    [Zero P] (n : ℕ) (hn : 100 ≤ n) (S : Set X) (L : Set (X × P))
    (initial : pathRange (n-n/20-1) L)
    (connected : SimplyConnectedSpace S ∧ SimplyConnectedSpace L)
    (homology : ∀ k,k≤n+1 → IsZero ((LocalRelativeHomology.integral k).obj
      (TopPair.ofSubset (X := TopCat.of L) {q : L | q.val.2 = 0}))) :
    pathRange (n+1) L := by
  let T : Set ↥L := {q | q.val.2 = 0}
  letI : SimplyConnectedSpace ↥L := connected.2
  have dim : 2 ≤ n-n/20-1 := by omega
  have rel := OrderedFaces.relative_disks_of_integral_vanishing (X := TopCat.of L)
    T (n-n/20-1) (n+1) dim initial.1 (fun k _ hk => homology k hk)
  exact ⟨rel,fun endpoint => pathFiber_of_relative_disks endpoint rel⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallG" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "Fpair" => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- The zero-polynomial inclusion is relatively connected through
degree n+1, and its genuine mapping-path fiber has the corresponding
disk extensions over every prescribed sphere, at every enlarged endpoint. -/
theorem original_good_path_spheres_of_comparison
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (compare : ∀ k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map Fpair)) :
    RelativeDiskContractions (n+1) ZeroG ∧
      ∀ endpoint : LargeG,SphereNullhomotopies (n+1) (PathFiber ZeroG endpoint) := by
  exact pathSpheresFromComparison n hn SmallG LargeG
    (original_good_relative_range (J := J) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol)
    (original_good_fibers_simplyConnected (J := J) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol)
    (original_good_pair_vanishing_of_relative_comparison (J := J) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol compare)

#print axioms original_good_path_spheres_of_comparison
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

