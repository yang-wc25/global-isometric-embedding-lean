import CriticalEmbedding.Coefficients.NativeLinkedRectangles
import CriticalEmbedding.Coefficients.NestedEvaluationNaturality
import CriticalEmbedding.Coefficients.NativeRetainedPairPresentation

/-! The two global evaluations of the common zero-polynomial resolution.
The target of each flag is the all-polynomial rectangle on its last
label. The two vertex maps read the very same primitive of the actual
retained energy costalk at each point of the lifted original zero locus. -/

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
open CategoryTheory NestedNormalFlags

private def mixedComparisonNodes {X Y P Q : TopCat.{0}} {τ : X ⟶ X} {υ : Y ⟶ Y}
    {I J L : Type} [Preorder I] [Preorder J] [Preorder L]
    (sm : I →o Carrier τ P) (lg : J →o Carrier υ Q)
    (left : L →o I) (right : L →o J) : L →o Carrier τ Q where
  toFun l := ⟨((sm (left l)).val.1,(lg (right l)).val.2),(sm (left l)).property⟩
  monotone' _ _ ij := ⟨(sm.monotone (left.monotone ij)).1,(lg.monotone (right.monotone ij)).2⟩

open CategoryTheory.Limits NormalHomologyCostalk LocalRelativeHomology
  SignedSubspaceChains SignedSingular CostalkFlagProducts NormalChains
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
  SingularSubdivision.Realization

private theorem evaluationPairEq {P Q : TopPair.{0}} (i j : P ⟶ Q)
    (eq : TopPair.Hom.fst i = TopPair.Hom.fst j) : i = j := by
  letI : Mono Q.map := (TopCat.mono_iff_injective Q.map).mpr Q.isEmbedding_map.injective
  apply MorphismProperty.Arrow.Hom.ext
  · change TopPair.Hom.snd i = TopPair.Hom.snd j
    apply (cancel_mono Q.map).mp
    rw [TopPair.Hom.w, TopPair.Hom.w, eq]
  · exact eq

private theorem evaluationPost {X Y : TopCat.{0}} (f : X ⟶ Y) (σ : Simplex X 0) :
    vertexPoint (post f σ) = f (vertexPoint σ) := by
  simp only [vertexPoint,post_map] <;> rfl

-- Evaluate each operator at the same vertex, before inserting the
-- particular projections and costalk families of the energy chart.
private theorem evaluationAtVertex {X Y Z : TopCat.{0}} {P Q : TopPair.{0}} {c : ℕ}
    {τ : X ⟶ X} {υ : Y ⟶ Y} {δ : Z ⟶ Z}
    (i : X ⟶ Y) (j : X ⟶ Z) (ei : τ ≫ i = i ≫ υ) (ej : τ ≫ j = j ≫ δ)
    (f : P ⟶ Q) (g : Q ⟶ Q) (ident : TopPair.Hom.fst g = TopPair.Hom.fst (𝟙 Q))
    (A : Operator υ c P) (B : Operator δ c Q)
    (a : Y → NormalChains.Group P c) (b : Z → NormalChains.Group Q c)
    (left : ∀ σ : Simplex Y 0, classOf P c (atVertex A σ) = a (vertexPoint σ))
    (right : ∀ σ : Simplex Z 0, classOf Q c (atVertex B σ) = b (vertexPoint σ))
    (image : ∀ x, (integral c).map f (a (i x)) = b (j x)) (σ : Simplex X 0) :
    classOf Q c (atVertex (NormalThomCoverCone.pull i ei (move f A)) σ) =
      classOf Q c (atVertex (NormalThomCoverCone.pull j ej (move g B)) σ) := by
  rw [pull_vertex,pull_vertex,move_vertex,move_vertex,left,right,
    evaluationPost,evaluationPost,evaluationPairEq g (𝟙 Q) ident,Functor.map_id]
  exact image (vertexPoint σ)

open NestedFlagTransport

-- On a zero flag the two endpoint labels coincide, so both arrows act
-- on precisely the vertex operator named by the original system.
theorem evaluationAlongZero {X Y M P : TopCat.{0}}
    (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M)
    (υ : Y ⟶ Y) (U : Set P) {J : Type} [Preorder J] (K : J →o Carrier υ P)
    (labels : I →o J) (φ : X ⟶ Y) (comm : τ ≫ φ = φ ≫ υ) (f : P ⟶ M) (good : MapsTo f U G)
    (sends : ∀ i, MapsTo φ (N i).val.1 (K (labels i)).val.1)
    (lands : ∀ i, MapsTo f (K (labels i)).val.2 (N i).val.2)
    {c : ℕ} (A : NestedFlagHomotopies.System υ U K c)
    (E : ∀ i, Operator (SignedSubspaceChains.deck υ (K i).val.1 (K i).property) c (region υ U (K i)))
    (initial : ∀ k (v : Flag J 0), A.value 0 k (c+k) rfl v = ModuleCat.ofHom ((E (v 0)).value k))
    (k : ℕ) (v : Flag I 0) :
    (along τ G N υ U K labels φ comm f good sends lands A).value 0 k (c+k) rfl v =
      ModuleCat.ofHom ((NormalThomCoverCone.pull
        (onCover τ N υ K labels φ sends (v 0))
        (onCover_deck τ N υ K labels φ comm sends (v 0))
        (move (parameterArrow τ G N υ U K labels f good lands (v 0)) (E (labels (v 0))))).value k) := by
  change _ ≫ A.value 0 k (c+k) rfl (labels.comp v) ≫ _ = _
  rw [initial] <;> rfl

private def evaluationHomotopy {A B : ChainComplex SingularChainComparison.IntMod ℕ}
    {P : TopPair.{0}} {c : ℕ}
    {x y z : A ⟶ NormalCycleTruncation.complex P c}
    {f : A ⟶ B} {g : B ⟶ NormalCycleTruncation.complex P c}
    {i : P ⟶ P} (left : x = z)
    (right : y = f ≫ g ≫ NormalCycleTruncation.pairMap (c := c) i)
    (ident : i = 𝟙 P) (h : _root_.Homotopy x y) : _root_.Homotopy z (f ≫ g) := by
  rw [ident,NormalCycleTruncation.pairMap_id,Category.comp_id] at right
  rw [← left,← right]
  exact h

end MatchedEnergyRoom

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
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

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
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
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
private abbrev evaluationInclusion : C(smallDisc,Disc) :=
  ⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩
local notation "inclD" => evaluationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
private abbrev evaluationMark : C(Disc,Mk) :=
  EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "μ" => evaluationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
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
local notation "rS" => realized eS retainedZeroSet Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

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

private abbrev evaluationPatches : Type _ := (t : Disc) → Patch t

variable (P₀ : evaluationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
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
    («a» := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    («a» := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => Prod.fst (Subtype.val w),continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames


local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "prim₂" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "sys₁" => calibratedSmallSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "sys₂" => NestedFlagTransport.elected υ trueGood fullN
  (fullFlip_squared full μ) (fullFlip_free full μ) ent₂ rs₂ off₂

def comparisonNodes : L →o Carrier τ (TopCat.of remaining) :=
  mixedComparisonNodes («τ» := τ) («υ» := υ) smallN fullN getM getF

local notation "N" => comparisonNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "id₁" => (𝟙 (TopCat.of X₁))
local notation "id₂" => (𝟙 (TopCat.of remaining))
local notation "comm₁" => (show τ ≫ id₁=id₁ ≫ τ from TopCat.ext fun _ => rfl)
local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)
local notation "pres" => (show MapsTo inclP smallGood trueGood from fun _ h => h)
local notation "pres₂" => (show MapsTo id₂ trueGood trueGood from fun _ h => h)
local notation "send₁" => (fun (l : L) => (show MapsTo id₁ (Prod.fst (Subtype.val (N l))) (Prod.fst (Subtype.val (smallN (getM l)))) from fun _ h => h))

theorem evaluationSends (l : L) :
    MapsTo φ (N l).val.1 (fullN (getF l)).val.1 :=
  fun _ h => full_sheet_inside (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
      ((F (getM l)).cover_maps h)

theorem evaluationLands (l : L) :
    MapsTo inclP (smallN (getM l)).val.2 (N l).val.2 :=
  fun _ h => l.property.1 ((F (getM l)).parameter_maps h)

local notation "send₂" => evaluationSends (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "land₁" => evaluationLands (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "land₂" => (fun (l : L) => (show MapsTo id₂ (Prod.snd (Subtype.val (fullN (getF l)))) (Prod.snd (Subtype.val (N l))) from fun _ h => h))
open NestedFlagTransport SignedNormalTotalHomotopy
local notation "v₁" => onCover τ N τ smallN getM id₁ send₁
local notation "v₂" => onCover τ N υ fullN getF φ send₂
local notation "commv₁" => onCover_deck τ N τ smallN getM id₁ comm₁ send₁
local notation "commv₂" => onCover_deck τ N υ fullN getF φ comm₂ send₂
local notation "p₁" => parameterArrow τ trueGood N τ smallGood smallN getM inclP pres land₁
local notation "p₂" => parameterArrow τ trueGood N υ trueGood fullN getF id₂ pres₂ land₂
local notation "entry₁" => (fun (l : L) => NormalThomCoverCone.pull (v₁ l) (commv₁ l) (move (p₁ l) (ent₁ (getM l))))
local notation "entry₂" => (fun (l : L) => NormalThomCoverCone.pull (v₂ l) (commv₂ l) (move (p₂ l) (ent₂ (getF l))))
local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem evaluationFullNear (j : JJ) (w : (fullN j).val.1) :
    (fullN j).val.2 ∈ 𝓝 (π₂ w.val) :=
  mem_interior_iff_mem_nhds.mp (RealizedAtlas.open_core (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    («a» := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards j
    w.property w.val.val.1.property)

local notation "ne₂" => evaluationFullNear (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

private theorem evaluationPush (w : X₁) :
    (CostalkFlagProducts.physicalGerm smallGood π₁ trueGood π₂ φ inclP (fun _ => rfl) pres w).push
      cDim (prim₁ w) = prim₂ (φ w) :=
  slice_pushes (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w

local notation "pushAt" => evaluationPush (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

theorem linked_vertex_read (l : L) (σ : Simplex (TopCat.of (N l).val.1) 0) :
    classOf _ cDim (atVertex (entry₁ l) σ)=classOf _ cDim (atVertex (entry₂ l) σ) := by
  exact evaluationAtVertex (c := cDim) (v₁ l) (v₂ l) (commv₁ l) (commv₂ l)
    (p₁ l) (p₂ l) (TopCat.ext fun _ => rfl) (ent₁ (getM l)) (ent₂ (getF l))
    (fun w => CostalkFlagProducts.value smallGood π₁ cDim prim₁ (Subtype.val w)
      (smallN (getM l)).val.2 (ne₁ (getM l) w))
    (fun w => CostalkFlagProducts.value trueGood π₂ cDim prim₂ (Subtype.val w)
      (fullN (getF l)).val.2 (ne₂ (getF l) w))
    (small_reads (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (getM l))
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (getF l))
    (fun u => CostalkFlagProducts.image_value smallGood π₁ cDim prim₁ trueGood π₂ prim₂
      φ inclP (fun _ => rfl) pres pushAt (smallN (getM l)).val.2 (N l).val.2 (land₁ l)
      (Subtype.val u) (ne₁ (getM l) (v₁ l u)) (ne₂ (getF l) (v₂ l u))) σ

def linkedVertex (l : L) : Comparison (entry₁ l) (entry₂ l) := by
  exact SignedNormalChainComparison.of_classes (entry₁ l) (entry₂ l)
    (TopCat.ext fun u => Subtype.ext (fullFlip_squared full ν u.val))
    (fun u eq => fullFlip_free full ν u.val (congrArg Subtype.val eq))
    (linked_vertex_read (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l)
    (fun k => off₂ (getF l) (cDim + k + 1) (Nat.lt_succ_of_le (Nat.le_add_right cDim k)))

local notation "vert" => linkedVertex (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "smSys" => along τ trueGood N τ smallGood smallN getM id₁ comm₁ inclP pres send₁ land₁ sys₁
local notation "lgSys" => along τ trueGood N υ trueGood fullN getF φ comm₂ id₂ pres₂ send₂ land₂ sys₂
local notation "tSmall" => NestedResolutionMaps.totalMap τ τ N smallN getM id₁ send₁ comm₁
local notation "tLarge" => NestedResolutionMaps.totalMap τ υ N fullN getF φ send₂ comm₂
local notation "smMap" => SignedNormalTotals.systemMap τ smallGood smallN sys₁
local notation "lgMap" => SignedNormalTotals.systemMap υ trueGood fullN sys₂
local notation "slicePair" => NestedEvaluationNaturality.ambientPair trueGood smallGood inclP pres
local notation "idPair" => NestedEvaluationNaturality.ambientPair trueGood trueGood id₂ pres₂
local notation "pushP" => NormalCycleTruncation.pairMap (c := cDim) slicePair

/-- Both compositions begin on the same linked resolution. The last
map on the small side is the actual zero-polynomial inclusion of pairs. -/
def linked_chain_homotopy : _root_.Homotopy (tSmall ≫ smMap ≫ pushP) (tLarge ≫ lgMap) := by
  let H₀ := homotopy_from_vertices τ trueGood N smSys lgSys (fullFlip_squared full ν) (fullFlip_free full ν)
    (fun l k high => off₂ (getF l) k high) entry₁ entry₂
    (evaluationAlongZero τ trueGood N τ smallGood smallN getM id₁ comm₁ inclP pres send₁ land₁
      sys₁ ent₁ (fun _ _ => rfl))
    (evaluationAlongZero τ trueGood N υ trueGood fullN getF φ comm₂ id₂ pres₂ send₂ land₂
      sys₂ ent₂ (elected_vertex υ trueGood fullN (fullFlip_squared full μ)
        (fullFlip_free full μ) ent₂ rs₂ off₂)) vert
  have smallEq := NestedEvaluationNaturality.chain_square τ trueGood τ smallGood N smallN getM id₁ comm₁
    inclP pres send₁ land₁ sys₁
  have largeEq := NestedEvaluationNaturality.chain_square τ trueGood υ trueGood N fullN getF φ comm₂
    id₂ pres₂ send₂ land₂ sys₂
  have ident : idPair=𝟙 (TopPair.ofSubset (X := TopCat.of remaining) trueGood) := by
    refine evaluationPairEq _ _ ?_
    exact TopCat.ext fun _ => rfl
  exact evaluationHomotopy smallEq largeEq ident H₀

theorem linked_homology_square (k : ℕ) :
    HomologicalComplex.homologyMap (tSmall ≫ smMap ≫ pushP) k=
      HomologicalComplex.homologyMap (tLarge ≫ lgMap) k :=
  (linked_chain_homotopy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    P₀ S).homologyMap_eq k

theorem actual_pair : slicePair=retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R := by
  refine evaluationPairEq _ _ ?_
  exact TopCat.ext fun _ => rfl

theorem original_linked_square (k : ℕ) :
    HomologicalComplex.homologyMap tSmall k ≫ HomologicalComplex.homologyMap smMap k ≫
        HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c := cDim)
          (retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)) k=
      HomologicalComplex.homologyMap tLarge k ≫ HomologicalComplex.homologyMap lgMap k := by
  rw [←actual_pair (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R]
  simpa only [HomologicalComplex.homologyMap_comp] using
    linked_homology_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.evaluationSends
#print axioms MatchedEnergyRoom.evaluationLands
#print axioms MatchedEnergyRoom.evaluationAlongZero
#print axioms MatchedEnergyRoom.linked_chain_homotopy
#print axioms MatchedEnergyRoom.linked_homology_square
#print axioms MatchedEnergyRoom.comparisonNodes
#print axioms MatchedEnergyRoom.linked_vertex_read
#print axioms MatchedEnergyRoom.linkedVertex
#print axioms MatchedEnergyRoom.actual_pair
#print axioms MatchedEnergyRoom.original_linked_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

