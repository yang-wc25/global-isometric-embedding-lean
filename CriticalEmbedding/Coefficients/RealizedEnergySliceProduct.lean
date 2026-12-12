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
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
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

section ZeroSection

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

end ZeroSection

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
  · obtain ⟨i,small⟩ := low.2
    exact (show ¬ (3 : ℕ) ≤ 2 by decide) ((hy.1 i).trans small)
  · let angle : Angles := fun i => (v i : Real.Angle)
    obtain ⟨Q,hQ⟩ := hy.2 angle l
    have vanishes : _root_.Inner.inner ℝ l (compression y.1.val y.2 angle Q) = 0 :=
      root Q.val Q.property
    have reads : compression y.1.val y.2 angle Q = l := hQ
    rw [reads] at vanishes
    exact (real_inner_self_pos.mpr hl).ne' vanishes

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
local notation:max "BoxS" j:arg N:arg => Subtype.val (neighborhood H.small (carrier H.small H.big f₀ j N))
local notation:max "BoxL" j:arg => Subtype.val (neighborhood H.big j)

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
  obtain ⟨closed,_,_⟩ := energy_exceptional_closed_on_small_and_marked (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R metric hn inj η frames hR hf hs
  have bigClosed := isClosed_energyExceptional (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs
  let N : Neighborhood (0:Tg) :=
    ⟨{v : Tg | v∈(eS).source ∧ (eS) v∈retainedS ∧
        ∀ hv : (eS) v∈retainedS,(⟨(eS) v,hv⟩ : retainedS)∈NS.val},
      coordinate_neighborhood (e := eS) (W := retainedS) (a := (0:Tg)) (w := q.val)
        (show (0:Tg)∈(eS).source from mem_univ _) (energyChart_center R hR centerEnergy)
        (closed.isOpen_compl.mem_nhds q.val.property) NS⟩
  let M₁ : Neighborhood ((0,0):Par) :=
    ⟨{v : Par | v∈(eL).source ∧ (eL) v∈remaining ∧
        ∀ hv : (eL) v∈remaining,(⟨(eL) v,hv⟩ : remaining)∈NL.val},
      coordinate_neighborhood (e := eL) (W := remaining) (a := ((0,0):Par)) (w := inclP q.val)
        (show ((0,0):Par)∈(eL).source from ⟨mem_univ _,mem_univ _⟩)
        (Prod.ext (energyChart_center R hR centerEnergy) rfl)
        (bigClosed.isOpen_compl.mem_nhds (inclP q.val).property) NL⟩
  let j : RadiusPair H.big := (fit H.big M₁).val
  have hS : BoxS j N ⊆ N.val := fun _ hv => (carrier_bounds H.small H.big f₀ j N hv).1
  have hL : BoxL j ⊆ M₁.val := (fit H.big M₁).property
  refine ⟨⟨j,N,fun p hp => (hS hp).2.1,fun p hp => (hL hp).2.1,?_,?_⟩⟩
  · exact fun p hp => (hS hp).2.2
  · exact fun p hp => (hL hp).2.2

variable (C₀ : Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL)
local notation "j₀" => C₀.target
local notation "N₀" => C₀.sourceBound
local notation "src" => carrier H.small H.big f₀ j₀ N₀
local notation "SBox" => originalPair H.small zeroG (RadiusPair.s src) (RadiusPair.r src)
local notation "LBox" => originalPair H.big largeG (RadiusPair.s j₀) (RadiusPair.r j₀)

def largeInto : LBox ⟶ LNative := by
  let eg (p : BoxL j₀) : Sphere × Pol := (eL) p.val
  have cont : Continuous eg := (eL).continuousOn.comp_continuous continuous_subtype_val
    (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have land (p : BoxL j₀) (hgood : p.val∈largeG) : eg p∈ambientGood :=
    ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (eg p).1 (eg p).2 (C₀.keepLarge p.property)).1,hgood⟩
  let ambient : C(↥(BoxL j₀),↥remaining) :=
    ⟨fun p => ⟨eg p,C₀.keepLarge p.property⟩,cont.subtype_mk _⟩
  let onGood : C({p : ↥(BoxL j₀) // p.val∈largeG},↥ambientGood) :=
    ⟨fun p => ⟨eg p.val,land p.val p.property⟩,(cont.comp continuous_subtype_val).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom ambient) (TopCat.ofHom onGood) rfl

def smallInto : SBox ⟶ SNative := by
  let eg (p : BoxS j₀ N₀) : Sphere := (eS) p.val
  have cont : Continuous eg := (eS).continuousOn.comp_continuous continuous_subtype_val (fun _ => mem_univ _)
  have land (p : BoxS j₀ N₀) (hgood : p.val∈zeroG) : (eg p,(0:Pol))∈ambientGood :=
    ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (eg p) 0 (C₀.keepSmall p.property)).1,hgood⟩
  let ambient : C(↥(BoxS j₀ N₀),↥retainedS) :=
    ⟨fun p => ⟨eg p,C₀.keepSmall p.property⟩,cont.subtype_mk _⟩
  let onGood : C({p : ↥(BoxS j₀ N₀) // p.val∈zeroG},{v : ↥ambientGood // v.val.2=0}) :=
    ⟨fun p => ⟨⟨(eg p.val,0),land p.val p.property⟩,rfl⟩,
      (((cont.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom ambient) (TopCat.ofHom onGood) rfl

local notation "sIn" => smallInto (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀
local notation "lIn" => largeInto (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀
local notation "arrow" => actualMap H.small H.big f₀ j₀ N₀

theorem native_pair_square : arrow ≫ lIn=sIn ≫ Fpair := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro point <;> rfl

/-- After the two actual hemisphere coordinate embeddings, the normal
product comparison is a homotopy of the two composites formed with
the specified original ambient-and-good pair inclusion. -/
def native_product_square (i : Mk) :=
  let localSquare := signed_product_square (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hf hs metric hn inj η frames q H j₀ N₀ i
  MarkedSliceProduct.ambient_square _ _ arrow sIn lIn Fpair
    (native_pair_square (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀) _ _ localSquare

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
