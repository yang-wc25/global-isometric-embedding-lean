import CriticalEmbedding.Coefficients.RealizedEnergySliceProduct
import CriticalEmbedding.Coefficients.MarkedRectangleRestrictions
import CriticalEmbedding.Coefficients.NativeEnergyDiscriminant

/-! Paired neighborhoods in the actual retained parameter and generator
spaces. Every given small and large neighborhood contains a matched
pair. The map on both generator domains is the restriction of the
same original marked-cover arrow. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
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

namespace EnergySliceProductCharts
open NormalSlicePatches NormalHomologyCostalk

private theorem realized_near {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    (e : OpenPartialHomeomorph P X) (W : Set X) (T : Set P) {v : P} {w : W}
    (ok : v∈e.source) (centerEq : e v=w.val) («near» : T∈𝓝 v) : realized e W T∈𝓝 w := by
  have h := realized_center e W (interior T) ok centerEq (mem_interior_iff_mem_nhds.mpr «near»)
  exact mem_of_superset ((realized_open e W (interior T) isOpen_interior).mem_nhds h)
    (fun u hz => ⟨hz.1,show e.symm u.val ∈ T from interior_subset (show e.symm u.val ∈ interior T from hz.2)⟩)

private theorem pairedRealizations {A B X Y : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph A X) (d : OpenPartialHomeomorph B Y)
    (S : Set X) (T : Set Y) (x : S) (y : T) (a : A) (b : B)
    (U : Neighborhood a) (V : Neighborhood b) (N : Neighborhood x) (M : Neighborhood y)
    (src : a ∈ e.source) (dst : b ∈ d.source) (cx : e a = x.val) (cy : d b = y.val)
    (small : ∀ p ∈ U.val, ∀ h : e p ∈ S, (⟨e p,h⟩ : S) ∈ N.val)
    (large : ∀ p ∈ V.val, ∀ h : d p ∈ T, (⟨d p,h⟩ : T) ∈ M.val) :
    realized e S U.val ∈ 𝓝 x ∧ realized e S U.val ⊆ N.val ∧
    realized d T V.val ∈ 𝓝 y ∧ realized d T V.val ⊆ M.val :=
  ⟨realized_near e S U.val (w := x) src cx U.property,
   realized_subset e S U.val N.val small,
   realized_near d T V.val (w := y) dst cy V.property,
   realized_subset d T V.val M.val large⟩

-- Project the square to the complete covers while both patches still
-- have arbitrary coordinate spaces and the lattice family is explicit.
open CategoryTheory MarkedRectangleRestrictions in
private theorem projectedCoverSquare {B I : Type} [TopologicalSpace B] {L : B → Type}
    [grp : ∀ p, AddCommGroup (L p)] (S : IntegralOrientationCover.Atlas (ι := I) L) (i : I)
    {D A D' A' : Type} [TopologicalSpace D] [TopologicalSpace A]
    [TopologicalSpace D'] [TopologicalSpace A']
    (U : Set D) (e : A ≃ₜ U) (μ : C(D,B)) (m : C(A,B)) (eq : ∀ a, m a = μ (e a).val)
    (V : Set D') (l : A' ≃ₜ V) (ν : C(D',B)) (n : C(A',B)) (nl : ∀ a, n a = ν (l a).val)
    (j : C(D,D')) (overMark : ∀ v, μ v = ν (j v)) (h : C(A,A'))
    (overPatch : ∀ v, j (e v).val = (l (h v)).val) (marks : ∀ v, m v = n (h v))
    (w : MarkedSliceProduct.Domain (X := TopCat.of A) S i m) :
    globalLift S μ ν j overMark (toFull S i U e μ m eq w).val =
      (toFull S i V l ν n nl (MarkedSliceProduct.lift (X := TopCat.of A) (Y := TopCat.of A')
        S i m n (TopCat.ofHom h) marks w)).val :=
  congrArg Subtype.val (MarkedRectangleRestrictions.global_square
    S i U e μ m eq V l ν n nl j overMark h overPatch w)

end EnergySliceProductCharts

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
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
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


local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))

/-- The full energy test in the matched rooms. The polynomial component
is already in the actual row space, so its parameter map is the identity. -/
abbrev rectangleAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)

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
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)

/-- Use the same test, at the literal zero polynomial. -/
abbrev rectangleZeroGood : Set Sphere :=
  {a | (a,(0:Pol)) ∈ ambientGood}

/-- The actual ambient map of the retained zero slice, before passing
to either the discriminant or the relative chain complex. -/
abbrev rectangleZeroInclusion : TopCat.of ↥retainedZeroSet ⟶ TopCat.of remaining :=
  TopCat.ofHom ⟨fun a => ⟨(a.val,0),a.property⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

local notation "smallG" => rectangleZeroGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
variable (q : ↥(energySliceDiscriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))
local notation "centerEnergy" => q.val.val
local notation "Tg" => EnergyTangentProduct (Subtype.val centerEnergy)
local notation "zeroG" => ({v : Tg | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val centerEnergy) v) (0 : Pol) α)} : Set Tg)
local notation "Par" => (Tg × Pol)
local notation "largeG" => good centerEnergy

open NormalSlicePatches
namespace EnergySliceProductCharts

variable (H : EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q)
local notation "eS" => energyProductHemisphere R hR centerEnergy
local notation "eL" => hemi centerEnergy
local notation "inclP" => rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "f₀" => inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R q
local notation "coordS" => H.small
local notation "coordL" => H.big

variable (NS : Neighborhood q.val) (NL : Neighborhood (rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R q.val))
local notation "BoxS" j:max N:max => ((neighborhood H.small (carrier H.small H.big f₀ j N)).val : Set Tg)
local notation "BoxL" j:max => ((neighborhood H.big j).val : Set Par)

variable (C₀ : Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL)
local notation "j₀" => C₀.target
local notation "N₀" => C₀.sourceBound
local notation "src" => carrier H.small H.big f₀ j₀ N₀
local notation "SBox" => originalPair H.small zeroG (RadiusPair.s src) (RadiusPair.r src)
local notation "LBox" => originalPair H.big largeG (RadiusPair.s j₀) (RadiusPair.r j₀)

open MarkedRectangleRestrictions
local notation "U" => realized eS (retainedZeroSet) (BoxS j₀ N₀)
local notation "V" => realized eL remaining (BoxL j₀)

private theorem small_good_iff (p : ↥(BoxS j₀ N₀)) :
    p.val∈zeroG ↔ (eS) p.val∈smallG :=
  ⟨fun onto => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((eS) p.val) 0 (C₀.keepSmall p.property)).1,onto⟩,And.right⟩

private theorem large_good_iff (p : ↥(BoxL j₀)) :
    p.val∈largeG ↔ (eL) p.val∈ambientGood :=
  ⟨fun onto => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((eL) p.val).1 ((eL) p.val).2 (C₀.keepLarge p.property)).1,onto⟩,And.right⟩

local notation "e₁" => realizeChart eS (retainedZeroSet) (BoxS j₀ N₀) (fun _ _ => mem_univ _) C₀.keepSmall
local notation "e₂" => realizeChart eL remaining (BoxL j₀) (fun _ _ => ⟨mem_univ _,mem_univ _⟩) C₀.keepLarge
local notation "Ds" => TopCat.of {v : ↥(BoxS j₀ N₀) // v.val ∉ zeroG}
local notation "Dt" => TopCat.of {v : ↥(BoxL j₀) // v.val ∉ largeG}
local notation "US" => ({p : ↥smallDisc | p.val∈U} : Set ↥smallDisc)
local notation "VL" => ({p : ↥Disc | p.val∈V} : Set ↥Disc)

def smallRootBox : Ds ≃ₜ US :=
  badCoordinates zeroG smallGood (BoxS j₀ N₀) U e₁
    (small_good_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀)
def largeRootBox : Dt ≃ₜ VL :=
  badCoordinates largeG trueGood (BoxL j₀) V e₂
    (large_good_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀)

local notation "sB" => smallRootBox (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀
local notation "lB" => largeRootBox (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀
local notation "imS" => ((fun p : smallDisc => Subtype.val p) ⁻¹' U)
local notation "imL" => ((fun p : Disc => Subtype.val p) ⁻¹' V)

theorem cofinal_rooms :
    U∈𝓝 q.val ∧ U⊆NS.val ∧ V∈𝓝 (inclP q.val) ∧ V⊆NL.val := by
  exact pairedRealizations eS eL retainedZeroSet remaining q.val (inclP q.val) (0 : Tg) ((0,0) : Par)
    (neighborhood H.small src) (neighborhood H.big j₀) NS NL (mem_univ _) ⟨mem_univ _,mem_univ _⟩
    (energyChart_center R hR centerEnergy) (Prod.ext (energyChart_center R hR centerEnergy) rfl)
    C₀.smallWithin C₀.largeWithin

theorem maps_rooms : MapsTo inclP U V := by
  exact realized_mapsTo (W := retainedZeroSet) («V» := remaining) («U» := BoxS j₀ N₀) (T := BoxL j₀)
    eS eL (fun _ _ => ⟨mem_univ _,mem_univ _⟩) C₀.keepSmall f₀
    (fun _ hp => (carrier_bounds H.small H.big f₀ j₀ N₀ hp).2.2) (inclP).hom (fun _ _ _ => rfl)

local notation "fD" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "discArrow" => (⟨fD,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "ref" => (fun (v : Tg) (_ : v∈BoxS j₀ N₀) (h : v∉zeroG) => h)
local notation "smallArrow" => locusArrow H.small H.big f₀ j₀ N₀ ref
local notation "ν" => markOn (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H j₀
local notation "μ" => ContinuousMap.comp ν (TopCat.Hom.hom smallArrow)

include hR hf hs frames in
def fullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
  ⟨discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis,
    mark_continuous (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)⟩

variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
local notation "globalM" => fullMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames basis
local notation "smallM" => ContinuousMap.comp globalM discArrow

theorem chart_mark (w : Dt) : ν w=globalM (lB w).val := by
  exact mark_unique (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R basis (lB w).val (ν w)
    (real_root (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R q H j₀ w)

theorem physical_rectangle_square (w : Ds) : discArrow (sB w).val=(lB (smallArrow w)).val := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext rfl rfl

local notation "lr" => chart_mark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames q H NS NL C₀ basis
local notation "physical" => physical_rectangle_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR q H NS NL C₀

theorem small_mark (w : Ds) : μ w=smallM (sB w).val :=
  (lr (smallArrow w)).trans (congrArg globalM (physical w).symm)

local notation "sr" => small_mark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames q H NS NL C₀ basis
variable (i : ProjectiveMark (E := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (SparseIntegerCharacters.oldRows z))
local notation "sourceBox" => toFull full i US sB smallM μ sr
local notation "targetBox" => toFull full i VL lB globalM ν lr
local notation "localφ" => MarkedSliceProduct.lift (X := Ds) (Y := Dt) full i μ ν smallArrow (fun _ => rfl)
local notation "globalφ" => globalLift full smallM globalM discArrow (fun _ => rfl)

/-- Both vertical maps are homeomorphisms onto the indicated
subspaces of the global original mark covers. Their horizontal map
acts on exactly the same lifted point as the zero-polynomial arrow. -/
theorem physical_cover_square (w : MarkedSliceProduct.Domain (X := Ds) full i μ) :
    globalφ (sourceBox w).val=(targetBox (localφ w)).val := by
  exact projectedCoverSquare (B := Mk) (I := Mk) (L := fun p : Mk => ↥(Orientation p))
    (grp := fun p : Mk => AddSubgroup.toAddCommGroup (Orientation p)) full i US sB smallM μ sr
    VL lB globalM ν lr discArrow (fun _ => rfl) (TopCat.Hom.hom smallArrow) physical (fun _ => rfl) w

end EnergySliceProductCharts
#print axioms EnergySliceProductCharts.cofinal_rooms
#print axioms EnergySliceProductCharts.physical_cover_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
