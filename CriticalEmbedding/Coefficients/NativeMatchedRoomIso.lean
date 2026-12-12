import CriticalEmbedding.Coefficients.NativeMatchedFlagCarriers
import CriticalEmbedding.Coefficients.RealizedProductComparison

/-! The original inclusion on each pair of matched rectangles is an integral
homology isomorphism in every degree. Both normals are read by the same residual. -/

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

section AbstractRoomReads

open CategoryTheory FlagStarRows.ClosedIncidence LocalRelativeHomology
  NormalHomologyCostalk NormalSlicePatches ResidualHomologyPatch IncidenceOrientation

private theorem mapRoomReads {A B U V Z : TopPair.{0}}
    (s : A ≅ U) (l : B ≅ V) (i : U ⟶ V) (j : A ⟶ B) (a : A ⟶ Z) (b : B ⟶ Z)
    (forward : s.hom ≫ i = j ≫ l.hom) (same : j ≫ b = a) (k : ℕ)
    (rs : (integral k).obj A ≅ (integral k).obj Z)
    (rl : (integral k).obj B ≅ (integral k).obj Z)
    (readS : rs.hom = (integral k).map a) (readL : rl.hom = (integral k).map b) :
    (integral k).map i ≫ ((integral k).mapIso l.symm ≪≫ rl).hom =
      ((integral k).mapIso s.symm ≪≫ rs).hom := by
  have back : i ≫ l.inv = s.inv ≫ j := by
    apply (cancel_epi s.hom).mp
    rw [← Category.assoc,forward,Category.assoc,Iso.hom_inv_id,Category.comp_id,
      Iso.hom_inv_id_assoc]
  have eq : i ≫ l.inv ≫ b = s.inv ≫ a := by
    rw [← Category.assoc,back,Category.assoc,same]
  change (integral k).map i ≫ (integral k).map l.inv ≫ rl.hom =
    (integral k).map s.inv ≫ rs.hom
  rw [readS,readL]
  simpa only [Functor.map_comp] using (integral k).congr_map eq

private def realizedRoomRead {P Y X : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace X] {F : P → Y} {a : P} {O : Set P}
    (A : ResidualCoordinates F a O) (G : Set P)
    (ga : ∀ p ∈ A.chart.source, p ∈ G ↔ (A.chart p).2 ≠ 0)
    (i : RadiusPair A) (e : OpenPartialHomeomorph P X) (W S : Set X)
    (src : (neighborhood A i).val ⊆ e.source)
    (ke : MapsTo e (neighborhood A i).val W)
    (se : ∀ p ∈ (neighborhood A i).val, p ∈ G ↔ e p ∈ S) (k : ℕ) :
    localGroup ((Subtype.val : W → X) ⁻¹' S) (realized e W (neighborhood A i).val) k ≅
      (integral k).obj (normalPair Y) :=
  (integral k).mapIso (chartPair e src ke se).symm ≪≫ NormalHomologyCostalk.model A G ga i k

private theorem realizedReadSquare {P Q Y X Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [TopologicalSpace X] [TopologicalSpace Z]
    {F : P → Y} {K : Q → Y} {a : P} {b : Q} {O : Set P} {R : Set Q}
    (A : ResidualCoordinates F a O) (B : ResidualCoordinates K b R)
    (G : Set P) (H : Set Q)
    (ga : ∀ p ∈ A.chart.source, p ∈ G ↔ (A.chart p).2 ≠ 0)
    (gb : ∀ q ∈ B.chart.source, q ∈ H ↔ (B.chart q).2 ≠ 0)
    (h : CostalkMapGerms.Germ G H a b) (i : RadiusPair A) (j : RadiusPair B)
    (within : (neighborhood A i).val ⊆ h.domain)
    (hit : MapsTo h.f (neighborhood A i).val (neighborhood B j).val)
    (same : ∀ p ∈ (neighborhood A i).val, K (h.f p) = F p)
    (e : OpenPartialHomeomorph P X) (d : OpenPartialHomeomorph Q Z)
    (W S : Set X) (V T : Set Z)
    (src : (neighborhood A i).val ⊆ e.source) (dst : (neighborhood B j).val ⊆ d.source)
    (ke : MapsTo e (neighborhood A i).val W) (kd : MapsTo d (neighborhood B j).val V)
    (se : ∀ p ∈ (neighborhood A i).val, p ∈ G ↔ e p ∈ S)
    (ld : ∀ p ∈ (neighborhood B j).val, p ∈ H ↔ d p ∈ T)
    (f : C(W,V)) (pres : MapsTo f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T))
    (eq : ∀ p ∈ (neighborhood A i).val, ∀ keep : e p ∈ W, (f ⟨e p,keep⟩).val = d (h.f p))
    (land : MapsTo f (realized e W (neighborhood A i).val) (realized d V (neighborhood B j).val))
    (k : ℕ) :
    (integral k).map (onPatch f pres land) ≫
      (realizedRoomRead B H gb j d V T dst kd ld k).hom =
      (realizedRoomRead A G ga i e W S src ke se k).hom := by
  exact mapRoomReads (chartPair e src ke se) (chartPair d dst kd ld)
    (onPatch f pres land) (h.pairMap within hit) (read A G ga i.s i.r) (read B H gb j.s j.r)
    (realized_map_square e d src dst ke kd se ld h within hit f pres eq land)
    (ResidualSliceCostalk.patch_square A B ga gb h i j within hit same) k
    (NormalHomologyCostalk.model A G ga i k) (NormalHomologyCostalk.model B H gb j k)
    (fullIso_hom A G ga i.s i.r i.hs i.hr i.box k) (fullIso_hom B H gb j.s j.r j.hs j.hr j.box k)

-- The mixed and large carriers have the same parameter set. Compare their
-- maps of pairs here, before the marked atlas and the two charts are chosen.
open MatchedNormalCarriers NestedNormalFlags in
private theorem matchedPatchSquare {X Y M P : TopCat.{0}} {I : Type*}
    (τ : X ⟶ X) (υ : Y ⟶ Y) (φ : X ⟶ Y) (f : M ⟶ P)
    (rooms : I → Rooms τ υ φ f) (G : Set M) (U : Set P) (good : MapsTo f G U)
    (i : I) (k : ℕ) {Z : ModuleCat.{0} ℤ}
    (s : (integral k).obj (region τ G (smallNodes τ υ φ f rooms i)) ≅ Z)
    (l : (integral k).obj (region υ U (largeNodes τ υ φ f rooms i)) ≅ Z)
    (sq : (integral k).map (onPatch f.hom good (rooms i).parameter_maps) ≫ l.hom = s.hom) :
    (integral k).map (enterSmall τ υ φ f rooms G U good i) ≫ l.hom = s.hom :=
  sq

private theorem isoHomFromRead {C : Type*} [Category C] {X Y Z : C}
    (s : X ≅ Z) (l : Y ≅ Z) (f : X ⟶ Y) (h : f ≫ l.hom = s.hom) :
    (s ≪≫ l.symm).hom = f := by
  apply (cancel_mono l.hom).mp
  change (s.hom ≫ l.inv) ≫ l.hom = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,h]

private theorem isIsoFromHom {C : Type*} [Category C] {X Y : C}
    (e : X ≅ Y) (f : X ⟶ Y) (h : e.hom = f) : IsIso f := by
  subst f
  infer_instance

private def numberFromRoomRead {A B : ModuleCat.{0} ℤ} (e : A ≅ B) (reading : B ≃+ ℤ) :
    A ≃+ ℤ :=
  (NormalOrientationClass.underlyingGroup e).trans reading

private theorem roomDegreePos (k : ℕ) : 0 < k+1-k/20 := by omega

private def normalNumberInFrame (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (c : ℕ) (pos : 0 < c) (dim : Module.finrank ℝ Y = c) :
    (integral c).obj (normalPair Y) ≃+ ℤ :=
  let w : Module.Basis (Fin c) ℝ Y := (Module.finBasis ℝ Y).reindex (finCongr dim)
  (NormalOrientationClass.positiveClassIso pos w).trans
    (IncidenceOrientation.evaluate basisSign w basisSign_self basisSign_comp)

private theorem zeroFromRoomRead (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (c : ℕ) (pos : 0 < c) (dim : Module.finrank ℝ Y = c)
    (k : ℕ) (above : c < k) {A : ModuleCat.{0} ℤ}
    (e : A ≅ (integral k).obj (normalPair Y)) : CategoryTheory.Limits.IsZero A :=
  CategoryTheory.Limits.IsZero.of_iso
    (NormalHomologyDegrees.original_off Y c pos dim k above.ne') e

end AbstractRoomReads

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
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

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
  (f := f) (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => (⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (retainedZeroSet) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F

open SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone RealizedProductComparison
local notation "G₀" => ({v : EnergyTangentProduct (Subtype.val a) |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val a) v) 0 α)} :
  Set (EnergyTangentProduct (Subtype.val a)))
private theorem smallGoodOn : ∀ v∈Bs,v∈G₀ ↔ (eS) v∈smallG := fun y hy =>
  ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((eS) y) 0 (T.boxes.keepSmall hy)).1,h⟩,And.right⟩

private theorem largeGoodOn : ∀ v∈Bl,v∈good a ↔ (eL) v∈ambientGood := fun y hy =>
  ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩

local notation "readS" => realizedRoomRead (H).small G₀ (H).source_good src eS retainedZeroSet smallG
  (fun _ _ => mem_univ _) T.boxes.keepSmall
  (smallGoodOn (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)
local notation "readL" => realizedRoomRead (H).big (good a) (H).target_good j₀ eL remaining ambientGood
  (fun _ _ => ⟨mem_univ _,mem_univ _⟩) T.boxes.keepLarge
  (largeGoodOn (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)


local notation "j₂" => actualMap T.physical.small T.physical.big f₀ j₀ N₀
local notation "f₂" => enterSmall τ υ φ inclP F smallGood trueGood (fun _ h => h) T
local notation "ns" => smallNodes τ υ φ inclP F
local notation "nl" => largeNodes τ υ φ inclP F

def smallRoomRead (k : ℕ) : Group (NestedNormalFlags.region τ smallGood (ns T)) k ≅
    (integral k).obj (normalPair (H).germ.read.toLinearMap.ker) :=
  readS k

def largeRoomRead (k : ℕ) : Group (NestedNormalFlags.region υ trueGood (nl T)) k ≅
    (integral k).obj (normalPair (H).germ.read.toLinearMap.ker) :=
  readL k

local notation "sr" => smallRoomRead (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T
local notation "lr" => largeRoomRead (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T

/-- Both maps to the normal group coincide at the level of the original maps
of pairs. On hemisphere coordinates the included point has polynomial zero. -/
theorem room_square (k : ℕ) : (integral k).map f₂ ≫ (lr k).hom=(sr k).hom := by
  refine matchedPatchSquare τ υ φ inclP F smallGood trueGood (fun _ h => h) T k (sr k) (lr k) ?_
  exact realizedReadSquare (H).small (H).big G₀ (good a) (H).source_good (H).target_good f₀ src j₀
    (fun _ hv => (carrier_bounds (H).small (H).big f₀ j₀ N₀ hv).2.1)
    (fun _ hv => (carrier_bounds (H).small (H).big f₀ j₀ N₀ hv).2.2)
    (fun _ _ => rfl) eS eL retainedZeroSet smallG remaining ambientGood
    (fun _ _ => mem_univ _) (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    T.boxes.keepSmall T.boxes.keepLarge
    (smallGoodOn (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)
    (largeGoodOn (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)
    (inclP).hom (fun _ h => h) (fun _ _ _ => rfl) maps k

def inclusionHomologyIso (k : ℕ) : Group (NestedNormalFlags.region τ smallGood (ns T)) k ≅
    Group (NestedNormalFlags.region υ trueGood (nl T)) k := sr k ≪≫ (lr k).symm

local notation "actualIso" => inclusionHomologyIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames T

theorem inclusionHomologyIso_hom (k : ℕ) : (actualIso k).hom=(integral k).map f₂ := by
  exact isoHomFromRead (sr k) (lr k) ((integral k).map f₂)
    (room_square (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T k)

theorem inclusion_isIso (k : ℕ) : IsIso ((integral k).map f₂) := by
  exact isIsoFromHom (actualIso k) ((integral k).map f₂)
    (inclusionHomologyIso_hom (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T k)

private def normalNumber : (integral cDim).obj (normalPair (H).germ.read.toLinearMap.ker) ≃+ ℤ :=
  normalNumberInFrame (H).germ.read.toLinearMap.ker cDim (roomDegreePos n) (H).dimension

def smallNumber : Group (NestedNormalFlags.region τ smallGood (ns T)) cDim ≃+ ℤ :=
  numberFromRoomRead (sr cDim)
    (normalNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)

def largeNumber : Group (NestedNormalFlags.region υ trueGood (nl T)) cDim ≃+ ℤ :=
  numberFromRoomRead (lr cDim)
    (normalNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)

theorem small_off (k : ℕ) (high : cDim<k) :
    IsZero (Group (NestedNormalFlags.region τ smallGood (ns T)) k) :=
  zeroFromRoomRead (H).germ.read.toLinearMap.ker cDim (roomDegreePos n) (H).dimension k high (sr k)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.room_square
#print axioms MatchedEnergyRoom.inclusion_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
