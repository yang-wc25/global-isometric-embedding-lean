import CriticalEmbedding.Coefficients.NativeEnergySliceCostalk
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Open neighborhoods in the two actual retained energy spaces and
naturality for the original global map of pairs. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open NormalHomologyCostalk CostalkMapGerms NormalSlicePatches LocalRelativeHomology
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private theorem cofinalPatchSquares {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S L : TopPair.{0}} (G : Set X) (H : Set Y) (f : C(X,Y)) (pres : MapsTo f G H)
    (pin : ∀ U : Set X, neighborhoodPair G U ⟶ S)
    (qin : ∀ V : Set Y, neighborhoodPair H V ⟶ L) (i : S ⟶ L)
    (sq : ∀ (U : Set X) (V : Set Y) (cut : MapsTo f U V),
      onPatch f pres cut ≫ qin V = pin U ≫ i)
    (q : X) (N : Neighborhood q) (M : Neighborhood (f q))
    (patches : ∃ (U : Set X) (V : Set Y), IsOpen U ∧ q∈U ∧ U⊆N.val ∧
      IsOpen V ∧ f q∈V ∧ V⊆M.val ∧ ∃ cut : MapsTo f U V,
        ∀ k, IsIso ((integral k).map (onPatch f pres cut))) :
    ∃ (U : Set X) (V : Set Y), IsOpen U ∧ q∈U ∧ U⊆N.val ∧
      IsOpen V ∧ f q∈V ∧ V⊆M.val ∧ ∃ cut : MapsTo f U V,
        let arrow := onPatch f pres cut
        arrow ≫ qin V = pin U ≫ i ∧ ∀ k,IsIso ((integral k).map arrow) ∧
          (integral k).map arrow ≫ (integral k).map (qin V) = (integral k).map (pin U) ≫ (integral k).map i := by
  obtain ⟨U,V,uo,qu,us,vo,qv,vs,cut,iso⟩ := patches
  have square := sq U V cut
  refine ⟨U,V,uo,qu,us,vo,qv,vs,cut,square,?_⟩
  intro k
  refine ⟨iso k,?_⟩
  simpa only [Functor.map_comp] using
    congrArg (fun a : neighborhoodPair G U ⟶ L => (integral k).map a) square

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) (SparseIntegerCharacters.oldRows z) K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})


local notation "RetainedSmall" => ((SmallBad)ᶜ : Set SphereFam)
local notation "RetainedLarge" => ((LargeBad)ᶜ : Set (SphereFam × Pol))

local notation "SmallG" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "LargeG" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "SmG" => ((Subtype.val : ↥RetainedSmall → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : ↥RetainedLarge → SphereFam×Pol) ⁻¹' LargeG)
local notation "smallToBig" => deletedAmbientInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "AtMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

local notation "oldPair" => TopPair.of (smallGoodIntoRetained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
  (smallGoodIntoRetained_embedding (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
local notation "largeKeeps" => large_good_retained (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "newPair" => SupportedSingular.actualPair (X := TopCat.of (SphereFam×Pol)) largeKeeps
local notation "Fpair" => nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

/-- Inclusion of the restricted source pair into the original good-pair
presentation using the polynomial-zero subset inside the large good space. -/
def sourcePatchIn (U : Set ↥RetainedSmall) : neighborhoodPair SmG U ⟶ oldPair := by
  let j : C({v : U | v.val∈SmG},ZeroG) :=
    ⟨fun p => ⟨⟨(p.val.val.val,0),p.property⟩,rfl⟩,
      ((((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        continuous_const).subtype_mk _).subtype_mk _)⟩
  exact TopPair.ofHom (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩) (TopCat.ofHom j) rfl

/-- Inclusion of the restricted target pair into the original enlarged
good subset and its retained ambient space. -/
def targetPatchIn (U : Set ↥RetainedLarge) : neighborhoodPair LgG U ⟶ newPair :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun p => ⟨p.val.val.val,p.property⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩) rfl

local notation "pin" => sourcePatchIn (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "qin" => targetPatchIn (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

theorem original_patch_square {U : Set ↥RetainedSmall} {V : Set ↥RetainedLarge} (cut : MapsTo smallToBig U V) :
    onPatch (smallToBig).hom (show MapsTo smallToBig SmG LgG from fun _ h => h) cut ≫ qin V =
      pin U ≫ Fpair := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl

/-- Every pair of neighborhoods of an original discriminant parameter and
its zero-polynomial image contains an open comparison of pairs. The
inclusions identify this local arrow with the restriction of the
prescribed global relative homology map in each degree. -/
theorem original_cofinal_open_slice
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (q : ↥RetainedSmall) (exc : q∉SmG) (N : Neighborhood q) (M' : Neighborhood (smallToBig q)) :
    ∃ (U : Set ↥RetainedSmall) (V : Set ↥RetainedLarge), IsOpen U ∧ q∈U ∧ U⊆N.val ∧
      IsOpen V ∧ smallToBig q∈V ∧ V⊆M'.val ∧ ∃ cut : MapsTo smallToBig U V,
        let arrow := onPatch (smallToBig).hom (show MapsTo smallToBig SmG LgG from fun _ h => h) cut
        arrow ≫ qin V = pin U ≫ Fpair ∧ ∀ k,IsIso ((integral k).map arrow) ∧
          (integral k).map arrow ≫ (integral k).map (qin V) = (integral k).map (pin U) ≫ (integral k).map Fpair := by
  exact cofinalPatchSquares (S := oldPair) (L := newPair) SmG LgG (smallToBig).hom
    (fun _ h => h) pin qin Fpair
    (fun U V cut => original_patch_square (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
      (U := U) (V := V) cut) q N M'
    (retained_energy_slice_open_patches (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric
      hn inj κ frames hR hf hsol q exc N M')

#print axioms sourcePatchIn
#print axioms targetPatchIn
#print axioms original_patch_square
#print axioms original_cofinal_open_slice

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
