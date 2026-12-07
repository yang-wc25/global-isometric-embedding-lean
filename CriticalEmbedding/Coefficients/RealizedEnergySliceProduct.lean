import CriticalEmbedding.Coefficients.OriginalEnergySliceProduct
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Cofinal realization of both products in the original retained
energy spaces. The induced relative chain homotopy uses the ambient
and good components of the actual zero-polynomial pair morphism. -/

noncomputable section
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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
local notation "good" a => {p : EnergyTangentProduct (a : Sphere).val × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a : Sphere).val p.1) p.2 α)}
local notation "except" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (q.1.val,q.2)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
  (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas x D raw z m ρ sf θ d ds b metric
  lo hi ε δ C code s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (v.val,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
variable (q : smallDisc)
local notation "a" => q.val.val
local notation "Tg" => EnergyTangentProduct (a).val
local notation "zeroG" => ({v : Tg | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a).val v) 0 α)} : Set Tg)
local notation "Par" => (Tg × Pol)
local notation "largeG" => good a
local notation "Eqs" basis pivot fr => spherePolynomialEquation D raw z sf ds x s c b R a basis pivot fr
local notation "atRow" => originalReadAt x b lo hi s

open NormalSlicePatches
local notation "Charts" => EnergySliceProductCharts D raw z m ρ sf θ d ds δ C code ε x s c b R q
namespace EnergySliceProductCharts

variable (H : Charts)
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "inclP" => deletedAmbientInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "Fpair" => nativeGoodPairArrow D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "SNative" => TopPair.of (smallGoodIntoRetained D raw z m ρ sf θ d ds δ C code ε x s c R)
  (smallGoodIntoRetained_embedding D raw z m ρ sf θ d ds δ C code ε x s c R)
local notation "LNative" => SupportedSingular.actualPair (X := TopCat.of (Sphere×Pol))
  (large_good_retained D raw z m ρ sf θ d ds δ C code ε x s c R)
local notation "f₀" => inclusionGerm D raw z m ρ sf θ d ds δ C code ε x s c R q
local notation "coordS" => H.small
local notation "coordL" => H.big

variable (NS : Neighborhood q.val) (NL : Neighborhood (inclP q.val))
local notation "BoxS" j N => (neighborhood H.small (carrier H.small H.big f₀ j N)).val
local notation "BoxL" j => (neighborhood H.big j).val

/-- The two Euclidean coordinate rectangles fit simultaneously in the
prescribed neighborhoods of the two real retained ambient spaces. -/
structure Realization where
  target : RadiusPair H.big
  sourceBound : Neighborhood (0:Tg)
  keepSmall : MapsTo eS (BoxS target sourceBound) (smallBadᶜ)
  keepLarge : MapsTo eL (BoxL target) remaining
  smallWithin : ∀ p∈BoxS target sourceBound,∀ h : (eS) p∈smallBadᶜ,(⟨(eS) p,h⟩ : smallBadᶜ)∈NS.val
  largeWithin : ∀ p∈BoxL target,∀ h : (eL) p∈remaining,(⟨(eL) p,h⟩ : remaining)∈NL.val

local notation "Real" => Realization D raw z m ρ sf θ d ds δ C code ε x s c b R hR q H NS NL

include frames hR hf hs hn inj in
theorem realizes : Nonempty Real := by
  obtain ⟨closed,_,_⟩ := energy_exceptional_closed_on_small_and_marked D raw z m ρ sf θ d ds δ C code ε
    x s c b R metric hn inj η frames hR hf hs
  have bigClosed := isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c b R metric hn inj η frames hR hf hs
  have S := coordinate_neighborhood (e := eS) (W := smallBadᶜ) (a := (0:Tg)) (w := q.val)
    (show (0:Tg)∈(eS).source from mem_univ _) (energyChart_center R hR a)
    (closed.isOpen_compl.mem_nhds q.val.property) NS
  have L := coordinate_neighborhood (e := eL) (W := remaining) (a := ((0,0):Par)) (w := inclP q.val)
    (show ((0,0):Par)∈(eL).source from ⟨mem_univ _,mem_univ _⟩) (Prod.ext (energyChart_center R hR a) rfl)
    (bigClosed.isOpen_compl.mem_nhds (inclP q.val).property) NL
  let N : Neighborhood (0:Tg) := ⟨_,S⟩
  let M₁ : Neighborhood ((0,0):Par) := ⟨_,L⟩
  let j := (fit H.big M₁).val
  have hS := carrier_bounds H.small H.big f₀ j N
  have hL := (fit H.big M₁).property
  refine ⟨⟨j,N,fun p hp => ((hS hp).1).2.1,fun p hp => (hL hp).2.1,?_,?_⟩⟩
  · exact fun p hp => ((hS hp).1).2.2
  · exact fun p hp => (hL hp).2.2

variable (C₀ : Real)
local notation "j₀" => C₀.target
local notation "N₀" => C₀.sourceBound
local notation "src" => carrier H.small H.big f₀ j₀ N₀
local notation "SBox" => originalPair H.small zeroG (src).s (src).r
local notation "LBox" => originalPair H.big largeG (j₀).s (j₀).r

def largeInto : LBox ⟶ LNative := by
  let eg (p : BoxL j₀) := (eL) p.val
  have cont : Continuous eg := (eL).continuousOn.comp_continuous continuous_subtype_val
    (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have land (p : BoxL j₀) (good : p.val∈largeG) : eg p∈ambientGood :=
    ⟨(not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R (eg p).1 (eg p).2 (C₀.keepLarge p.property)).1,good⟩
  exact TopPair.ofHom
    (TopCat.ofHom ⟨fun p => ⟨eg p,C₀.keepLarge p.property⟩,cont.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p => ⟨eg p.val,land p.val p.property⟩,(cont.comp continuous_subtype_val).subtype_mk _⟩) rfl

def smallInto : SBox ⟶ SNative := by
  let eg (p : BoxS j₀ N₀) := (eS) p.val
  have cont : Continuous eg := (eS).continuousOn.comp_continuous continuous_subtype_val (fun _ => mem_univ _)
  have land (p : BoxS j₀ N₀) (good : p.val∈zeroG) : (eg p,(0:Pol))∈ambientGood :=
    ⟨(not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R (eg p) 0 (C₀.keepSmall p.property)).1,good⟩
  exact TopPair.ofHom
    (TopCat.ofHom ⟨fun p => ⟨eg p,C₀.keepSmall p.property⟩,cont.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p => ⟨⟨(eg p.val,0),land p.val p.property⟩,rfl⟩,
      ((((cont.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _)).subtype_mk _⟩) rfl

local notation "sIn" => smallInto D raw z m ρ sf θ d ds δ C code ε x s c b R hR q H NS NL C₀
local notation "lIn" => largeInto D raw z m ρ sf θ d ds δ C code ε x s c b R hR q H NS NL C₀
local notation "arrow" => actualMap H.small H.big f₀ j₀ N₀

theorem native_pair_square : arrow ≫ lIn=sIn ≫ Fpair := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl

/-- After the two actual hemisphere coordinate embeddings, the normal
product comparison is a homotopy of the two composites formed with
the specified original ambient-and-good pair inclusion. -/
def native_product_square (i : Mk) :=
  MarkedSliceProduct.ambient_square _ _ arrow sIn lIn Fpair
    (native_pair_square D raw z m ρ sf θ d ds δ C code ε x s c b R hR q H NS NL C₀) _ _
    (signed_product_square D raw z m ρ sf θ d ds δ C code ε x s c b R hf hs metric hn inj η frames q H j₀ N₀ i)

/-- At each retained zero-polynomial discriminant point and for any
two prescribed neighborhoods, choose the common physical germ, the
two rectangles and a mark chart containing the actual root. -/
def cofinal_native_product_square :=
  let H₀ : Charts := (exists_energy_slice_product_charts D raw z m ρ sf θ d ds δ C code ε
    x s c b R hR hf hs metric hn inj η frames q).some
  let box := (realizes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames q H₀ NS NL).some
  native_product_square D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
    q H₀ NS NL box ((full).atPoint H₀.mark)

end EnergySliceProductCharts

#print axioms EnergySliceProductCharts.realizes
#print axioms EnergySliceProductCharts.native_pair_square
#print axioms EnergySliceProductCharts.native_product_square
#print axioms EnergySliceProductCharts.cofinal_native_product_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
