import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.NativeLinkedFullSystem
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
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits Set Function
open NestedNormalFlags NestedFlagTransport NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedSingular SignedNormalChainComparison
  OriginalNormalProductComparison NormalThomCoverCone CostalkFlagProducts SingularSubdivision.Realization
  NestedEvaluationVertices SignedNormalTotalHomotopy

open NormalHomologyCostalk Filter
open scoped Topology

/-- Use the public vertex equation of the reading square before
specialising the inventory. This avoids synthesizing two instances
of the same calibrated chain map with expanded carrier terms. -/
private theorem linkedSmallFace (d : MatchedRoomEntryTransport.ReadingSquare)
    (k : ℕ) (v : d.vertices) :
    d.systemA.value 0 k (d.k+k) rfl v =
      ModuleCat.ofHom ((d.packetA.val (v 0)).value k) := rfl

/-- Factor both naturality squares and their comparison before carrying
any manifold or inventory.  The identity on the second pair is forced. -/
private def linkedEvaluationSquare {X Y M P : TopCat.{0}}
    {I J W : Type} [Preorder I] [Preorder J] [Preorder W] {c : ℕ}
    (τ : X ⟶ X) (υ : Y ⟶ Y) («G» : Set M) (U : Set P)
    (N : I →o Carrier τ M) (A : J →o Carrier τ P) (B : W →o Carrier υ M)
    (r : I →o J) (s : I →o W) (φ : X ⟶ Y)
    (cid : τ ≫ 𝟙 X = 𝟙 X ≫ τ) (cm : τ ≫ φ = φ ≫ υ)
    (inc : P ⟶ M) (good : MapsTo inc U «G») (same : MapsTo (𝟙 M) «G» «G»)
    (src : ∀ i, MapsTo (𝟙 X) (N i).val.1 (A (r i)).val.1)
    (dst : ∀ i, MapsTo φ (N i).val.1 (B (s i)).val.1)
    (sm : ∀ i, MapsTo inc (A (r i)).val.2 (N i).val.2)
    (big : ∀ i, MapsTo (𝟙 M) (B (s i)).val.2 (N i).val.2)
    (sq : ∀ x, τ (τ x) = x) (fr : ∀ x, τ x ≠ x)
    (off : ∀ i : I, ∀ k : ℕ, c<k → IsZero (NormalChains.Group (region τ «G» (N i)) k))
    (small : NestedFlagHomotopies.System τ U A c) (large : NestedFlagHomotopies.System υ «G» B c)
    (Ea : ∀ a, Operator (SignedSubspaceChains.deck τ (A a).val.1 (A a).property) c (region τ U (A a)))
    (Eb : ∀ b, Operator (SignedSubspaceChains.deck υ (B b).val.1 (B b).property) c (region υ «G» (B b)))
    (va : ∀ k (v : Flag J 0), small.value 0 k (c+k) rfl v = ModuleCat.ofHom ((Ea (v 0)).value k))
    (vb : ∀ k (v : Flag W 0), large.value 0 k (c+k) rfl v = ModuleCat.ofHom ((Eb (v 0)).value k))
    (vertex : ∀ i, Comparison
      (NormalThomCoverCone.pull (c:=c) (onCover τ N τ A r (𝟙 X) src i)
        (onCover_deck τ N τ A r (𝟙 X) cid src i)
        (move (parameterArrow τ «G» N τ U A r inc good sm i) (Ea (r i))))
      (NormalThomCoverCone.pull (c:=c) (onCover τ N υ B s φ dst i)
        (onCover_deck τ N υ B s φ cm dst i)
        (move (parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i) (Eb (s i))))) :
    _root_.Homotopy
      (NestedResolutionMaps.totalMap τ τ N A r (𝟙 X) src cid ≫
        SignedNormalTotals.systemMap τ U A small ≫
        NormalCycleTruncation.pairMap (c:=c) (NestedEvaluationNaturality.ambientPair «G» U inc good))
      (NestedResolutionMaps.totalMap τ υ N B s φ dst cm ≫
        SignedNormalTotals.systemMap υ «G» B large) := by
  let opA := fun i => NormalThomCoverCone.pull (c:=c) (onCover τ N τ A r (𝟙 X) src i)
    (onCover_deck τ N τ A r (𝟙 X) cid src i)
    (move (parameterArrow τ «G» N τ U A r inc good sm i) (Ea (r i)))
  let opB := fun i => NormalThomCoverCone.pull (c:=c) (onCover τ N υ B s φ dst i)
    (onCover_deck τ N υ B s φ cm dst i)
    (move (parameterArrow τ «G» N υ «G» B s (𝟙 M) same big i) (Eb (s i)))
  let H₀ := homotopy_from_vertices (c:=c) τ «G» N
    (along τ «G» N τ U A r (𝟙 X) cid inc good src sm small)
    (along τ «G» N υ «G» B s φ cm (𝟙 M) same dst big large) sq fr off opA opB
    (evaluationAlongZero τ «G» N τ U A r (𝟙 X) cid inc good src sm small Ea va)
    (evaluationAlongZero τ «G» N υ «G» B s φ cm (𝟙 M) same dst big large Eb vb) vertex
  have ident : NestedEvaluationNaturality.ambientPair «G» «G» (𝟙 M) same =
      𝟙 (TopPair.ofSubset (X:=M) «G») :=
    evaluationPairEq _ _ (TopCat.ext fun _ => rfl)
  exact evaluationHomotopy (c:=c)
    (NestedEvaluationNaturality.chain_square (c:=c) τ «G» τ U N A r (𝟙 X) cid inc good src sm small)
    (NestedEvaluationNaturality.chain_square (c:=c) τ «G» υ «G» N B s φ cm (𝟙 M) same dst big large)
    ident H₀

/-- Push a single homology square through the *same* pair comparison.
No rewriting of the ambient chart presentation is required. -/
private theorem linkedEvaluationHomology
    {A B C : ChainComplex SingularChainComparison.IntMod ℕ}
    {P Q : TopPair.{0}} {c : ℕ} (i j : P ⟶ Q) (eq : i = j)
    (f : A ⟶ B) (g : B ⟶ NormalCycleTruncation.complex P c)
    (s : A ⟶ C) (t : C ⟶ NormalCycleTruncation.complex Q c) (k : ℕ)
    (row : HomologicalComplex.homologyMap (f ≫ g ≫ NormalCycleTruncation.pairMap (c:=c) i) k =
      HomologicalComplex.homologyMap (s ≫ t) k) :
    HomologicalComplex.homologyMap f k ≫ HomologicalComplex.homologyMap g k ≫
        HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c:=c) j) k =
      HomologicalComplex.homologyMap s k ≫ HomologicalComplex.homologyMap t k := by
  subst j
  simpa only [HomologicalComplex.homologyMap_comp] using row

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))
private abbrev linkedOperatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedOperatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedOperatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedOperatorModelNorm linkedOperatorModelSpace linkedOperatorModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)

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

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => calibrationSmallFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "π₂" => calibrationLargeFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullN" => normalRoomCarrier (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "prim₂" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "ent₂" => linkedFullOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "sys₁" => calibratedSmallSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "sys₂" => linkedFullSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "N" => comparisonNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "id₁" => (𝟙 (TopCat.of X₁))
local notation "id₂" => (𝟙 (TopCat.of remaining))
local notation "comm₁" => (show τ ≫ id₁=id₁ ≫ τ from TopCat.ext fun _ => rfl)
local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)
local notation "pres" => (show MapsTo inclP smallGood trueGood from fun _ h => h)
local notation "pres₂" => (show MapsTo id₂ trueGood trueGood from fun _ h => h)
local notation "send₁" => (fun (l : L) => (show MapsTo id₁ (Prod.fst (Subtype.val (N l))) (Prod.fst (Subtype.val (smallN (getM l)))) from fun _ h => h))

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
include S in
private abbrev linkedSmallPull := (fun (l : L) => NormalThomCoverCone.pull (c := cDim) (v₁ l) (commv₁ l) (move (c := cDim) (p₁ l) (ent₁ (getM l))))

local notation "entry₁" => linkedSmallPull (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
include S in
private abbrev linkedLargePull := (fun (l : L) => NormalThomCoverCone.pull (c := cDim) (v₂ l) (commv₂ l) (move (c := cDim) (p₂ l) (ent₂ (getF l))))

local notation "entry₂" => linkedLargePull (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem evaluationFullNear (j : JJ) (w : (fullN j).val.1) :
    (fullN j).val.2 ∈ 𝓝 (π₂ w.val) :=
  normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ j
    w.val.val.1 w.property

local notation "ne₂" => evaluationFullNear (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

local notation "read₁" => small_reads (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

theorem linked_vertex_read (l : L) (σ : Simplex (TopCat.of (N l).val.1) 0) :
    classOf _ cDim (atVertex (entry₁ l) σ)=classOf _ cDim (atVertex (entry₂ l) σ) := by
  exact evaluationAtVertex (c := cDim)
    (X := TopCat.of (N l).val.1) (Y := TopCat.of (smallN (getM l)).val.1)
    (Z := TopCat.of (fullN (getF l)).val.1) (P := region τ smallGood (smallN (getM l)))
    (Q := region τ trueGood (N l)) (v₁ l) (v₂ l) (commv₁ l) (commv₂ l)
    (p₁ l) (p₂ l) (TopCat.ext fun _ => rfl) (ent₁ (getM l)) (ent₂ (getF l))
    (fun w => CostalkFlagProducts.value smallGood π₁ cDim prim₁ (Subtype.val w)
      (smallN (getM l)).val.2 (ne₁ (getM l) w))
    (fun w => CostalkFlagProducts.value trueGood π₂ cDim prim₂ (Subtype.val w)
      (fullN (getF l)).val.2 (ne₂ (getF l) w))
    (read₁ (getM l))
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (getF l))
    -- This link lands in its full room, which may exceed the matched target.
    -- Read the same primitive at the same lifted point in that actual room.
    (fun u => value_square_into (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
      (getM l) (N l).val.2 (land₁ l) (v₁ l u) (ne₂ (getF l) (v₂ l u))) σ

def linkedVertex (l : L) : Comparison (entry₁ l) (entry₂ l) := by
  exact SignedNormalChainComparison.of_classes (entry₁ l) (entry₂ l)
    (TopCat.ext fun u => Subtype.ext (fullFlip_squared full ν u.val))
    (fun u eq => fullFlip_free full ν u.val (congrArg Subtype.val eq))
    (linked_vertex_read (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l)
    (fun k => off₂ (getF l) (cDim + k + 1) (Nat.lt_succ_of_le (Nat.le_add_right cDim k)))

local notation "vert" => linkedVertex (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "smSys" => along (c := cDim) τ trueGood N τ smallGood smallN getM id₁ comm₁ inclP pres send₁ land₁ sys₁
local notation "lgSys" => along (c := cDim) τ trueGood N υ trueGood fullN getF φ comm₂ id₂ pres₂ send₂ land₂ sys₂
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
  exact linkedEvaluationSquare (X:=TopCat.of X₁) (Y:=TopCat.of X₂) (M:=TopCat.of remaining)
    (I:=L) (W:=JJ) (c:=cDim) τ υ trueGood smallGood N smallN fullN getM getF φ comm₁ comm₂
    inclP pres pres₂ send₁ send₂ land₁ land₂ (fullFlip_squared full ν) (fullFlip_free full ν)
    (fun l k high => off₂ (getF l) k high) sys₁ sys₂ ent₁ ent₂
    (by
      unfold calibratedSmallSystem calibratedSmall
      exact linkedSmallFace _)
    (linked_full_vertex (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    vert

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
  exact linkedEvaluationHomology (c:=cDim) slicePair _ (actual_pair (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    tSmall smMap tLarge lgMap k
    (linked_homology_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S k)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.linked_vertex_read
#print axioms MatchedEnergyRoom.linkedVertex
#print axioms MatchedEnergyRoom.linked_chain_homotopy
#print axioms MatchedEnergyRoom.linked_homology_square
#print axioms MatchedEnergyRoom.actual_pair
#print axioms MatchedEnergyRoom.original_linked_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

