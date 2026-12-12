import CriticalEmbedding.Coefficients.OriginalEnergySliceProduct
import CriticalEmbedding.Coefficients.FullEnergyRegularLocus
import CriticalEmbedding.Coefficients.SupportedSingularPairs
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Cofinal realization of both products in the original retained
energy spaces. The induced relative chain homotopy uses the ambient
and good components of the actual zero-polynomial pair morphism. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

section ZeroSection
open CategoryTheory NormalHomologyCostalk

-- Use the actual inclusion of the zero slice in the good subspace.
-- Both components reduce to the corresponding native pair maps.
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] [Zero P]
  (S : Set X) (T : Set (X × P)) («G» : Set (X × P))
  (zeroTest : ∀ x, x∈S ↔ (x,(0 : P))∈T) (keep : «G» ⊆ T)

local notation "zeroPart" => ({v : ↥«G» | Prod.snd (Subtype.val v) = 0} : Set ↥«G»)

private abbrev zeroInto : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨fun x => ⟨(x.val,0),(zeroTest _).mp x.property⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

private abbrev zeroProject : TopCat.of zeroPart ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun v => ⟨v.val.val.1,(zeroTest _).mpr (by
    have eq : (v.val.val.1,(0 : P)) = v.val.val := Prod.ext rfl v.property.symm
    exact (congrArg (fun p => p∈T) eq).mpr (keep v.val.property))⟩,
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

private theorem zeroProject_embedding :
    Topology.IsEmbedding (zeroProject S T «G» zeroTest keep) := by
  let u : ↥zeroPart → ↥S := zeroProject S T «G» zeroTest keep
  let v : ↥S → X × P := fun x => (x.val,0)
  have eq : v ∘ u =
      (Subtype.val : ↥«G» → X × P) ∘ (Subtype.val : ↥zeroPart → ↥«G») :=
    funext fun p => Prod.ext rfl p.property.symm
  apply Topology.IsEmbedding.of_comp (f := u) (g := v)
    (zeroProject S T «G» zeroTest keep).hom.continuous (continuous_subtype_val.prodMk continuous_const)
  rw [eq]
  exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

private abbrev zeroPair :
    TopPair.of (zeroProject S T «G» zeroTest keep) (zeroProject_embedding S T «G» zeroTest keep) ⟶
      SupportedSingular.actualPair (X := TopCat.of (X × P)) keep :=
  TopPair.ofHom (zeroInto S T zeroTest) (SupportedSingular.embed (X := TopCat.of «G») zeroPart) (by
    apply ConcreteCategory.hom_ext
    intro v
    exact Subtype.ext (Prod.ext rfl v.property))

private theorem fitRetainedBoxes {A B J : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : OpenPartialHomeomorph A X) (d : OpenPartialHomeomorph B (X × P))
    (x : S) (NS : Neighborhood x) (NL : Neighborhood (zeroInto S T zeroTest x))
    (src : a ∈ e.source) (dst : b ∈ d.source)
    (cx : e a = x.val) (cy : d b = (x.val, (0 : P))) (opened : IsOpen T)
    (small : J → Neighborhood a → Set A) (large : J → Set B)
    (bound : ∀ j N, small j N ⊆ N.val)
    (chooseBox : ∀ M : Neighborhood b, {j : J // large j ⊆ M.val})
    {Z : Type*} (build : ∀ (j : J) (N : Neighborhood a),
      MapsTo e (small j N) S → MapsTo d (large j) T →
      (∀ p ∈ small j N, ∀ h : e p ∈ S, (⟨e p,h⟩ : S) ∈ NS.val) →
      (∀ p ∈ large j, ∀ h : d p ∈ T, (⟨d p,h⟩ : T) ∈ NL.val) → Z) :
    Nonempty Z := by
  have smallOpen : IsOpen S := by
    have eq : S = (fun y : X => (y,(0 : P))) ⁻¹' T := Set.ext zeroTest
    rw [eq]
    exact opened.preimage (continuous_id.prodMk continuous_const)
  let N : Neighborhood a :=
    ⟨{p | p ∈ e.source ∧ e p ∈ S ∧ ∀ h : e p ∈ S, (⟨e p,h⟩ : S) ∈ NS.val},
      NormalSlicePatches.coordinate_neighborhood e S (w := x) src cx (smallOpen.mem_nhds x.property) NS⟩
  let M : Neighborhood b :=
    ⟨{p | p ∈ d.source ∧ d p ∈ T ∧ ∀ h : d p ∈ T, (⟨d p,h⟩ : T) ∈ NL.val},
      NormalSlicePatches.coordinate_neighborhood d T (w := zeroInto S T zeroTest x) dst cy
        (opened.mem_nhds (zeroInto S T zeroTest x).property) NL⟩
  let j := chooseBox M
  have hS := bound j.val N
  have hL : large j.val ⊆ M.val := j.property
  exact ⟨build j.val N (fun _ hp => (hS hp).2.1) (fun _ hp => (hL hp).2.1)
    (fun _ hp => (hS hp).2.2) (fun _ hp => (hL hp).2.2)⟩

private structure RetainedPairSquare {A B U V : TopPair.{0}} (j : A ⟶ B) (f : U ⟶ V) where
  small : A ⟶ U
  large : B ⟶ V
  commutes : j ≫ large = small ≫ f

private def retainedChartSquare {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} {G₁ : Set A} {G₂ : Set B}
    (h : CostalkMapGerms.Germ G₁ G₂ a b) (U : Set A) (V : Set B)
    (insidePreimage : U ⊆ h.domain ∩ (h.f ⁻¹' V))
    (e : OpenPartialHomeomorph A X) (d : OpenPartialHomeomorph B (X × P))
    (src : U ⊆ e.source) (dst : V ⊆ d.source)
    (ke : MapsTo e U S) (kd : MapsTo d V T)
    (se : ∀ p ∈ U, p ∈ G₁ → (e p,(0 : P)) ∈ «G»)
    (ld : ∀ p ∈ V, p ∈ G₂ → d p ∈ «G»)
    (comm : ∀ p ∈ U, d (h.f p) = (e p,(0 : P))) :
    RetainedPairSquare (h.pairMap (A := U) (B := V)
      (fun _ hp => (insidePreimage hp).1) (fun _ hp => (insidePreimage hp).2)) (zeroPair S T «G» zeroTest keep) := by
  have ce : Continuous (fun p : U => e p.val) :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun p => src p.property)
  have cd : Continuous (fun p : V => d p.val) :=
    d.continuousOn.comp_continuous continuous_subtype_val (fun p => dst p.property)
  let smallAmbient : C(↥U,↥S) :=
    ⟨fun p => ⟨e p.val,ke p.property⟩,ce.subtype_mk _⟩
  let largeAmbient : C(↥V,↥T) :=
    ⟨fun p => ⟨d p.val,kd p.property⟩,cd.subtype_mk _⟩
  let smallGood : C({p : ↥U // p.val ∈ G₁},↥zeroPart) :=
    ⟨fun p => ⟨⟨(e p.val.val,0),se _ p.val.property p.property⟩,rfl⟩,
      (((ce.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  let largeGood : C({p : ↥V // p.val ∈ G₂},↥«G») :=
    ⟨fun p => ⟨d p.val.val,ld _ p.val.property p.property⟩,
      (cd.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨TopPair.ofHom (TopCat.ofHom smallAmbient) (TopCat.ofHom smallGood) rfl,
    TopPair.ofHom (TopCat.ofHom largeAmbient) (TopCat.ofHom largeGood) rfl,?_⟩
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro p
    exact Subtype.ext (comm p.val.val p.val.property)
  · apply TopCat.ext
    intro p
    exact Subtype.ext (comm p.val p.property)

-- Read the two signed operators directly from the comparison.  No local
-- chart choices or placeholders are needed in the ambient homotopy.
open SignedNormalChainComparison OriginalNormalProductComparison in
private def ambientOfComparison {X₀ Y₀ : TopCat.{0}} {τ : X₀ ⟶ X₀} {υ : Y₀ ⟶ Y₀}
    {c : ℕ} {A B U V : TopPair.{0}} (j : A ⟶ B) (s : A ⟶ U) (l : B ⟶ V)
    (f : U ⟶ V) (square : j ≫ l = s ≫ f)
    {Φ : X₀ ⟶ Y₀} {equiv : τ ≫ Φ = Φ ≫ υ} {small : Operator τ c A} {large : Operator υ c B}
    (H : Comparison (move j small) (NormalThomCoverCone.pull Φ equiv large)) :=
  MarkedSliceProduct.ambient_square Φ equiv j s l f square small large H

private theorem noRetainedLowRank {ι : Type*} {r : ι → ℕ}
    (good : ∀ i, 3 ≤ r i) (low : ∃ i, r i ≤ 2) : False := by
  obtain ⟨i,hi⟩ := low
  exact (show ¬ (3 : ℕ) ≤ 2 by decide) ((good i).trans hi)

private theorem noSurjectiveAnnihilator {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : W → V) (onto : Surjective g) (l : V) (hl : l ≠ 0)
    (ann : ∀ w, _root_.Inner.inner ℝ l (g w) = 0) : False := by
  obtain ⟨w,hw⟩ := onto l
  have zero := ann w
  rw [hw] at zero
  exact (real_inner_self_pos.mpr hl).ne' zero

end ZeroSection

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
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:arg => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => (({p : Sphere×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈except})ᶜ : Set (Sphere×Pol))
local notation:max "hemi" a:arg => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)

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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct

local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedS" => ((smallBad)ᶜ : Set Sphere)

-- Rank and surjectivity are the two native good-fiber tests.  In the
-- full polynomial space the coefficient map is the identity.
private abbrev realizedEnergyGood : Set (Sphere × Pol) :=
  {p | (∀ i,3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ α : Angles,Surjective (compression p.1.val p.2 α)}

local notation "ambientGood" => realizedEnergyGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R

private theorem realizedGoodRetained : ambientGood ⊆ remaining := by
  intro y hy exc
  rcases exc.2 with low | ⟨v,l,hl,root,_⟩
  · exact noRetainedLowRank hy.1 low.2
  · let angle : Angles := fun i => (v i : Real.Angle)
    exact noSurjectiveAnnihilator (compression y.1.val y.2 angle) (hy.2 angle) l hl
      (fun Q => root Q.val Q.property)

local notation "keeps" => realizedGoodRetained (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "zeroTestAt" => (fun _ : Sphere => Iff.rfl)
private abbrev realizedAmbientInclusion : TopCat.of retainedS ⟶ TopCat.of remaining :=
  zeroInto retainedS remaining zeroTestAt

local notation "inclP" => realizedAmbientInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "Fpair" => zeroPair retainedS remaining ambientGood zeroTestAt keeps
local notation "SNative" => TopPair.of (zeroProject retainedS remaining ambientGood zeroTestAt keeps)
  (zeroProject_embedding retainedS remaining ambientGood zeroTestAt keeps)
local notation "LNative" => SupportedSingular.actualPair (X := TopCat.of (Sphere × Pol)) keeps

variable (q : ↥(energySliceDiscriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))
local notation "centerEnergy" => q.val.val
local notation "Tg" => EnergyTangentProduct (Subtype.val centerEnergy)
local notation "zeroG" => ({v : Tg | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val centerEnergy) v) (0 : Pol) α)} : Set Tg)
local notation "Par" => (Tg × Pol)
local notation "largeG" => good centerEnergy

-- Resolve the residual coordinates before specializing to the retained
-- subtype. These are the inherited spaces of the same sphere point.
private abbrev realizedTangentSpace {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev realizedPairSpace {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

private abbrev realizedTangentFinite {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v) := inferInstance

private abbrev realizedPairFinite {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] realizedTangentSpace realizedPairSpace
  realizedTangentFinite realizedPairFinite

open NormalSlicePatches
local notation "Charts" => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
namespace EnergySliceProductCharts

variable (H : EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q)
local notation "eS" => energyProductHemisphere R hR centerEnergy
local notation "eL" => hemi centerEnergy
local notation "f₀" => inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R q
local notation "coordS" => H.small
local notation "coordL" => H.big

variable (NS : Neighborhood q.val)
  (NL : Neighborhood (realizedAmbientInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R q.val))

-- Elaborate the two neighborhood applications once, before the dependent
-- fields of Realization. Keep them reducible to the original carrier sets.
private abbrev realizationSourceSet (j : RadiusPair H.big) (N : Neighborhood (0 : Tg)) : Set Tg :=
  (neighborhood H.small (carrier H.small H.big f₀ j N)).val
private abbrev realizationTargetSet (j : RadiusPair H.big) : Set Par :=
  (neighborhood H.big j).val

local notation:max "BoxS" j:arg N:arg => realizationSourceSet (f := f) (lo := lo) (hi := hi)
  (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H j N
local notation:max "BoxL" j:arg => realizationTargetSet (f := f) (lo := lo) (hi := hi)
  (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H j

set_option genSizeOf false in
set_option genInjectivity false in
/-- The two Euclidean coordinate rectangles fit simultaneously in the
prescribed neighborhoods of the two real retained ambient spaces. -/
structure Realization where
  target : RadiusPair H.big
  sourceBound : Neighborhood (0:Tg)
  keepSmall : MapsTo eS (BoxS target sourceBound) retainedS
  keepLarge : MapsTo eL (BoxL target) remaining
  smallWithin : ∀ p∈BoxS target sourceBound,∀ h : (eS) p∈retainedS,(⟨(eS) p,h⟩ : retainedS)∈NS.val
  largeWithin : ∀ p∈BoxL target,∀ h : (eL) p∈remaining,(⟨(eL) p,h⟩ : remaining)∈NL.val

local notation "RealizedBoxes" => Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL

include frames hR hf hs hn inj in
theorem realizes : Nonempty RealizedBoxes := by
  have opened := (isClosed_energyExceptional (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs).isOpen_compl
  exact fitRetainedBoxes (a := (0 : Tg)) (b := ((0,0) : Par)) (J := RadiusPair H.big)
    (Z := RealizedBoxes) retainedS remaining zeroTestAt eS eL q.val NS NL
    (mem_univ _) ⟨mem_univ _,mem_univ _⟩ (energyChart_center R hR centerEnergy)
    (Prod.ext (energyChart_center R hR centerEnergy) rfl) opened
    (fun j N => BoxS j N) (fun j => BoxL j)
    (fun j N _ h => (carrier_bounds H.small H.big f₀ j N h).1) (fit H.big)
    (fun j N ks kl ws wl => ⟨j,N,ks,kl,ws,wl⟩)

variable (C₀ : Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL)
local notation "j₀" => C₀.target
local notation "N₀" => C₀.sourceBound
local notation "src" => carrier H.small H.big f₀ j₀ N₀
local notation "SBox" => originalPair H.small zeroG (RadiusPair.s src) (RadiusPair.r src)
local notation "LBox" => originalPair H.big largeG (RadiusPair.s j₀) (RadiusPair.r j₀)

local notation "arrow" => actualMap H.small H.big f₀ j₀ N₀

private def realizedChartMaps : RetainedPairSquare arrow Fpair :=
  retainedChartSquare retainedS remaining ambientGood zeroTestAt keeps f₀ (BoxS j₀ N₀) (BoxL j₀)
    (fun _ h => (carrier_bounds H.small H.big f₀ j₀ N₀ h).2) eS eL
    (fun _ _ => mem_univ _) (fun _ _ => ⟨mem_univ _,mem_univ _⟩) C₀.keepSmall C₀.keepLarge
    (fun p hp hg => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eS) p) 0 (C₀.keepSmall hp)).1,hg⟩)
    (fun p hp hg => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eL) p).1 ((eL) p).2 (C₀.keepLarge hp)).1,hg⟩)
    (fun _ _ => rfl)

local notation "chartMaps" => realizedChartMaps (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀

def largeInto : LBox ⟶ LNative := (chartMaps).large

def smallInto : SBox ⟶ SNative := (chartMaps).small

local notation "sIn" => smallInto (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀
local notation "lIn" => largeInto (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀

theorem native_pair_square : arrow ≫ lIn=sIn ≫ Fpair :=
  (chartMaps).commutes

/-- After the two actual hemisphere coordinate embeddings, the normal
product comparison is a homotopy of the two composites formed with
the specified original ambient-and-good pair inclusion. -/
def native_product_square (i : Mk) :=
  ambientOfComparison arrow sIn lIn Fpair
    (native_pair_square (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀)
    (signed_product_square (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hf hs metric hn inj η frames q H j₀ N₀ i)

/-- At each retained zero-polynomial discriminant point and for any
two prescribed neighborhoods, choose the common physical germ, the
two rectangles and a mark chart containing the actual root. -/
def cofinal_native_product_square :=
  let H₀ : Charts := (exists_energy_slice_product_charts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R hR hf hs metric hn inj η frames q).some
  let box : Realization (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H₀ NS NL :=
    (realizes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
      x s c b R hR hf hs metric hn inj η frames q H₀ NS NL).some
  native_product_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    q H₀ NS NL box ((full).atPoint H₀.mark)

end EnergySliceProductCharts

#print axioms EnergySliceProductCharts.realizes
#print axioms EnergySliceProductCharts.native_pair_square
#print axioms EnergySliceProductCharts.native_product_square
#print axioms EnergySliceProductCharts.cofinal_native_product_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
