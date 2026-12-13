import CriticalEmbedding.Coefficients.NativeLinkedRectangles
import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
import CriticalEmbedding.Coefficients.CalibratedRectangleHomology

/-! The zero-polynomial chart on a linked original room uses its full
tangent ball. The two lifts are the two integral primitives of its
actual normal costalk, and the calibrated signed product induces an
isomorphism in every homological degree. -/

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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

namespace MatchedEnergyRoom

private theorem linkedPositiveDegree (m : ℕ) : 0 < m+1-m/20 := by omega

private def movePrimitive {B : Type*} (A : B → Type*) [∀ b,AddCommGroup (A b)] {i j : B}
    (eq : i=j) (v : IntegralOrientationCover.Primitive (A i)) : IntegralOrientationCover.Primitive (A j) :=
  ⟨Eq.ndrec (motive := A) v.val eq,by cases eq; exact v.property⟩

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch IntegralOrientationCover SignedNormalChainComparison
  SingularSubdivision.Realization SignedSingular NormalChains LocalRelativeHomology

-- The image of this particular class is the generator read on the
-- physical sheet. Pull its integer coordinate back along the slice map.
private theorem linkedSourcePrimitive {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (s : A ≃+ B) (ξ : C ≃+ B) (x : A) (t : Primitive C) (eqn : s x = ξ t.val) :
    ∃ g : A ≃+ ℤ, g x = 1 := by
  obtain ⟨g,hg⟩ := t.property
  have back : ξ.symm (s x) = t.val :=
    (congrArg ξ.symm eqn).trans (ξ.symm_apply_apply t.val)
  exact ⟨s.trans (ξ.symm.trans g),(congrArg g back).trans hg⟩

-- Use the evaluation isomorphism on the actual chart before expanding
-- the marked sheet and the representative of its costalk generator.
private theorem linkedRoomPrimitive {P Y B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
    {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
    (U : Set P) (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
    (e : OpenPartialHomeomorph P B) (W : Set B) (G : Set W) (i : RadiusPair H)
    (src : (neighborhood H i).val ⊆ e.source) (kept : MapsTo e (neighborhood H i).val W)
    (agree : ∀ p∈(neighborhood H i).val,∀ h : e p∈W,((⟨e p,h⟩ : W)∈G ↔ p∈U))
    (q : W) (hq : q∈realized e W (neighborhood H i).val) (bad : q∉G)
    (k : ℕ) (x : Primitive (costalk G q k))
    (around : realized e W (neighborhood H i).val ∈ 𝓝 q) :
    ∃ r : localGroup G (realized e W (neighborhood H i).val) k ≃+ ℤ,
      r (x.val.val ⟨_,around⟩) = 1 := by
  let v := RealizedPrimitiveEvaluation.onRoom H U good e W G i src kept agree q hq bad k x
  have hv : v.val = x.val.val ⟨_,around⟩ :=
    RealizedPrimitiveEvaluation.onRoom_read H U good e W G i src kept agree q hq bad k x
  obtain ⟨r,hr⟩ := v.property
  exact ⟨r,(congrArg r hv.symm).trans hr⟩

-- Fix the normal basis and its numerical read in the same coordinate
-- model. Local constancy holds for that read, whichever basis was chosen.
private theorem linkedRoomIso {V Y : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {F : V → Y} {a : V} {O : Set V}
    (H : ResidualCoordinates F a O) (G : Set V) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    (i : RadiusPair H) {P : TopPair.{0}} (R : originalPair H G i.s i.r ≅ P)
    {X : TopCat.{0}} (τ : X ⟶ X) (round : τ ≫ τ=𝟙 X) (free : ∀ x,τ x≠x)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y = c)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet) (de : ∀ x,e (τ x)=((e x).1,IntegralOrientationCover.flip (e x).2))
    (v : X → NormalChains.Group P c) (prim : ∀ x,∃ r : NormalChains.Group P c ≃+ ℤ,r (v x)=1)
    (stable : ∀ x,∀ᶠ y in 𝓝 x,v y=v x) (odd : ∀ x,v (τ x)= -v x)
    (A : Operator τ c P)
    (ev : ∀ σ : Simplex X 0,classOf P c (atVertex A σ)=v (CostalkFlagProducts.vertexPoint σ)) (k : ℕ) :
    IsIso (NormalProductHomology.induced A k) := by
  let b : Module.Basis (Fin c) ℝ Y := (Module.finBasis ℝ Y).reindex (finCongr dim)
  let read : NormalChains.Group P c ≃+ ℤ := (NormalOrientationClass.underlyingGroup
    ((integral c).mapIso R.symm ≪≫ fullIso H G good i.s i.r i.hs i.hr i.box c)).trans
      (SignedNormalCharts.normalRead Y pos b)
  exact CalibratedRectangleHomology.induced_isIso H G good i R τ round free c pos b e de v prim
    (CostalkVertexOperators.continuous_number (P := P) (c := c) (X := X) v stable read)
    odd A ev k

end MatchedEnergyRoom

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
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
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev linkedRoomInclusion : C(smallDisc,Disc) :=
  ⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩
local notation "inclD" => linkedRoomInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
private abbrev linkedRoomMark : C(Disc,Mk) :=
  EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "μ" => linkedRoomMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F
open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => Subtype.val (Prod.fst (Subtype.val w)),
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,↥retainedZeroSet)))
local notation "π₂" => fullEnergyCarrierFoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))

private abbrev linkedRoomPatches : Type _ := (t : Disc) → Patch t

variable (P₀ : linkedRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "atE" t:max => Prod.fst (Subtype.val (Subtype.val (t : Disc)))
local notation "linkModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (atE t)) × Pol)
local notation "linkOrigin" => (fun t : Disc => ((0,Prod.snd (Subtype.val (Subtype.val t))) : linkModelAt t))
local notation "chartE" => (fun t : Disc => hemi (atE t))
local notation "coords" => (fun t : Disc => EnergyOrientationPatch.coord (P₀ t))
local notation "guards" => fullEnergyRoomGuard (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullRoom" => RealizedAtlas.room (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    (a := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    (a := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => Prod.fst (Subtype.val w),continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames


local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
  (l : FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "T" => getM l
local notation "p₀" => MatchedEnergyRoom.center T
local notation "H₀" => MatchedEnergyRoom.physical T
local notation "a" => Subtype.val (Subtype.val p₀)
local notation "eS" => energyProductHemisphere R hR a
local notation "j₀" => EnergySliceProductCharts.Realization.target (MatchedEnergyRoom.boxes T)
local notation "N₀" => EnergySliceProductCharts.Realization.sourceBound (MatchedEnergyRoom.boxes T)
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p₀
local notation "src" => carrier (EnergySliceProductCharts.small H₀) (EnergySliceProductCharts.big H₀) f₀ j₀ N₀
local notation "Bs" => ((neighborhood (EnergySliceProductCharts.small H₀) src).val : Set (EnergyTangentProduct (Subtype.val a)))
local notation "rS" => realized eS retainedZeroSet Bs
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "sS" => markedSet full (MatchedEnergyRoom.markChart T) locS ν
local notation "g₀" => ({v : EnergyTangentProduct (Subtype.val a) |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val a) v) 0 α)} :
  Set (EnergyTangentProduct (Subtype.val a)))
local notation "Xloc" => TopCat.of (Prod.fst (Subtype.val (smallN T)))
local notation "d₁" => SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (smallN T))) (Subtype.property (smallN T))
local notation "smallB" => EnergySliceProductCharts.smallRootBox (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR p₀ H₀ (MatchedEnergyRoom.first T) (MatchedEnergyRoom.second T) (MatchedEnergyRoom.boxes T)
local notation "tan" => (ResidualHomologyPatch.Base («F» := fun u : EnergyTangentProduct (Subtype.val a) =>
  RegularProjectionGerm.residual (EnergySliceProductCharts.germ H₀) (u,0)) («a» := 0) (RadiusPair.s src))
local notation "baseIso" => Homeomorph.trans (Homeomorph.symm smallB)
  (SplitRoomHomology.zeroBase (EnergySliceProductCharts.small H₀) g₀ (EnergySliceProductCharts.source_good H₀) src)
local notation "sat" => small_saturated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "sheetIso" => PrimitiveSheetCoordinates.markedCoordinates full ν (MatchedEnergyRoom.markChart T) locS sat

def smallTangentSheet : Xloc ≃ₜ tan × Sheet :=
  (sheetIso).trans ((baseIso).prodCongr (Homeomorph.refl _))

local notation "chart" => smallTangentSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

theorem smallTangentSheet_flip (w : Xloc) : chart (d₁ w)=((chart w).1,flip (chart w).2) := by
  let Q := ((baseIso).prodCongr (Homeomorph.refl Sheet))
  exact congrArg Q (PrimitiveSheetCoordinates.markedCoordinates_flip full ν (MatchedEnergyRoom.markChart T) locS sat w)

local notation "slice" => sliceOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Lclass" => NormalChains.Group (region τ smallGood (smallN T)) cDim
local notation "ptClass" => (fun w : Xloc => CostalkFlagProducts.value smallGood π₁ cDim prim₁ (Subtype.val w) (Prod.snd (Subtype.val (smallN T))) (ne₁ T w))
local notation "entry" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S T

include S in
def actualSmallGenerator (w : X₁) : Primitive (costalk smallGood (π₁ w) cDim) :=
  let y : X₂ := φ w
  let t := @movePrimitive Mk (fun v : Mk => ↥(Orientation v))
    (fun v : Mk => AddSubgroup.toAddCommGroup (Orientation v)) _ _ y.property.symm ((full).primitive y.val.2)
  ⟨prim₁ w,linkedSourcePrimitive (slice w) (S.coefficient y.val.1) (prim₁ w) t
    (slice_pushes (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w)⟩

local notation "generator" => actualSmallGenerator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem actualSmallGenerator_val (w : X₁) : (generator w).val=prim₁ w := rfl

private theorem small_matches (u : EnergyTangentProduct (a).val) (hp : u∈Bs) (kept : (eS) u∈retainedZeroSet) :
    (⟨(eS) u,kept⟩ : ↥retainedZeroSet)∈smallGood ↔ u∈g₀ :=
  ⟨And.right,fun v => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
      ((eS) u) 0 kept).1,v⟩⟩

local notation "actual_match" => small_matches (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "srcS" => (show Bs⊆(eS).source from fun _ _ => mem_univ _)
local notation "actualIso" => RealizedRoomReadings.rectangleIso (EnergySliceProductCharts.small H₀) g₀ eS retainedZeroSet smallGood
  src srcS (EnergySliceProductCharts.Realization.keepSmall (MatchedEnergyRoom.boxes T)) actual_match

theorem small_class_primitive (w : Xloc) : ∃ e : Lclass ≃+ ℤ,e (ptClass w)=1 := by
  exact linkedRoomPrimitive (H₀).small g₀ (H₀).source_good eS retainedZeroSet smallGood
    src srcS (MatchedEnergyRoom.boxes T).keepSmall actual_match (π₁ w.val)
    w.property.1 w.val.val.1.property cDim (generator w.val) (ne₁ T w)

theorem linked_small_room_homology (k : ℕ) : IsIso (NormalProductHomology.induced entry k) := by
  have sq : d₁ ≫ d₁=𝟙 Xloc := TopCat.ext fun w => Subtype.ext (fullFlip_squared full ν w.val)
  have free (w : Xloc) : d₁ w≠w := fun eq => fullFlip_free full ν w.val (congrArg Subtype.val eq)
  have neg (w : Xloc) : ptClass (d₁ w)= -ptClass w :=
    congrArg (fun t : costalk smallGood (π₁ w.val) cDim => t.val ⟨(smallN T).val.2,ne₁ T w⟩)
      (smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w.val)
  exact linkedRoomIso (P := region τ smallGood (smallN T)) (X := Xloc)
    (H₀).small g₀ (H₀).source_good src actualIso d₁ sq free
    cDim (linkedPositiveDegree n) (H₀).dimension chart
    (smallTangentSheet_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l)
    ptClass (small_class_primitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l)
    (small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S T) neg entry
    (small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S T) k

theorem linked_small_room_chain_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap
    (NormalCycleTruncation.chainMap entry) k) :=
  NormalCycleTruncation.chainMap_isIso entry k (linked_small_room_homology (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames P₀ S l k)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.smallTangentSheet
#print axioms MatchedEnergyRoom.smallTangentSheet_flip
#print axioms MatchedEnergyRoom.actualSmallGenerator
#print axioms MatchedEnergyRoom.actualSmallGenerator_val
#print axioms MatchedEnergyRoom.small_class_primitive
#print axioms MatchedEnergyRoom.linked_small_room_homology
#print axioms MatchedEnergyRoom.linked_small_room_chain_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

