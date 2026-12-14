import CriticalEmbedding.Coefficients.NativeMatchedSlicePrimitives
import CriticalEmbedding.Coefficients.RetainedThomHomology
import CriticalEmbedding.Coefficients.RetainedMarkArrow
import CriticalEmbedding.Coefficients.NativeDeletedMarkComparison

/-! Signed homology of the actual retained inclusion. The exceptional
set is removed in both pullbacks before transporting their common
marked arrow to the two physical discriminants. No room labels,
orientation patches or calibrated operators are needed here. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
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

section Pullback

open CategoryTheory ColorCarrier.RelativeDisks RetainedThomHomology

variable {n : ℕ} {E V J O : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype J] [TopologicalSpace O]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (kernel : Torus (n/20) → Submodule ℝ V)
  (row : Torus (n/20) → OldLine n → V →L[ℝ] ℝ)
  (c : J → Frequency (n/20) →₀ ℂ) (radius : OldLine n → ℝ)
  («π» : C(O,ProjectiveMark (E := E) A)) (flip₀ : C(O,O)) (overBase : ∀ o,«π» (flip₀ o)=«π» o)
  (bad : Set ((OldLine n → EnergyColumnSpace E) × (J → V →L[ℝ] E)))

local notation "bigLift" => MarkedPullback A kernel row c radius «π»
local notation "smallLift" => {t : bigLift // PullbackSmall A kernel row c radius «π» t}
local notation "inc" => TopCat.ofHom (pullbackSmallEquiv A kernel row c radius «π»).toFun
local notation "d₀" => smallPullbackDeck A kernel row c radius «π» flip₀ overBase
local notation "e₀" => pullbackDeck A kernel row c radius «π» flip₀ overBase
local notation "leftSet" => ({t : smallLift | t.val.val.1.val.2 ∉ bad} : Set smallLift)
local notation "rightSet" => ({t : bigLift | t.val.1.val.2 ∉ bad} : Set bigLift)
local notation "leftInv" => (show SignedExcision.Invariant d₀ leftSet from fun _ => Iff.rfl)
local notation "rightInv" => (show SignedExcision.Invariant e₀ rightSet from fun _ => Iff.rfl)
local notation "keep" => (show MapsTo inc leftSet rightSet from fun _ h => h)

-- Instantiate the two deletion maps over an arbitrary marking cover.
-- The square records the individual cover point, even without a global
-- orientation. Its commuting bottom edge is the restricted inclusion.
private theorem retainedMarkedTransfer {U W : TopCat.{0}}
    (τ : U ⟶ U) (υ : W ⟶ W) (g : U ⟶ W) (hg : τ ≫ g = g ≫ υ)
    (u₀ : U → O) (v₀ : W → O) (k : ℕ)
    (source : retainedMarkedComparison A kernel row c radius «π» flip₀ overBase bad k)
    (square : ∃ (s : leftSet ≃ₜ U) (l : rightSet ≃ₜ W),
      (∀ x, s (SignedSubspaceChains.deck d₀ leftSet leftInv x) = τ (s x)) ∧
      (∀ y, l (SignedSubspaceChains.deck e₀ rightSet rightInv y) = υ (l y)) ∧
      (∀ x, u₀ (s x) = x.val.val.val.2) ∧ (∀ y, v₀ (l y) = y.val.val.2) ∧
      ∀ x, l (retainedMap inc leftSet rightSet keep x) = g (s x)) :
    IsIso (HomologicalComplex.homologyMap (SignedChainComplex.mapComplex τ υ g hg) k) :=
  transferOnRetained (R := O) d₀ e₀ inc
    (pullbackDeck_forward A kernel row c radius «π» flip₀ overBase)
    leftSet rightSet leftInv rightInv keep τ υ g hg
    (fun t : leftSet => t.val.val.val.2) (fun t : rightSet => t.val.val.2)
    u₀ v₀ k source square

end Pullback

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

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

open CategoryTheory MarkedRectangleRestrictions
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom.RetainedResolution

open RetainedThomHomology

local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)

theorem marked_inclusion_isIso (k : ℕ) (bound : k≤n/20+1) :
    IsIso (HomologicalComplex.homologyMap (SignedChainComplex.mapComplex τ υ φ comm₂) k) := by
  let T₀ := full
  let «π» : C(T₀.Total,Mk) := ⟨T₀.proj,T₀.isCoveringMap.continuous⟩
  let flip₀ : C(T₀.Total,T₀.Total) := ⟨T₀.deck,T₀.continuous_deck⟩
  let overBase : ∀ o,«π» (flip₀ o)=«π» o := fun _ => rfl
  have fee : k+1 < n+6-cDim := marked_degree_room (n := n) bound
  exact retainedMarkedTransfer (E := Nrm x) (V := Old x) (J := J) (O := T₀.Total)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip₀ overBase except
    τ υ φ comm₂
    (fun u : X₁ => u.val.2) (fun v : X₂ => v.val.2) k
    (original_retained_orientation_homology
      (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs k fee)
    (retained_mark_arrow_square
      (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames T₀ canonical)

end MatchedEnergyRoom.RetainedResolution
#print axioms MatchedEnergyRoom.RetainedResolution.marked_inclusion_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
