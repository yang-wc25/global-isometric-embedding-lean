import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.NativeLinkedFullSystem

/-! Compare the two signed normal operators on the actual linked cover.
The small component supplies the domain on the orientation sheet. The full
component supplies the parameter region. In particular, the second reading
takes place on the full region even when the matched region is smaller. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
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
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

/-- Restricting the free involution to the actual lift preserves both
involution laws. The comparison then needs only the vertex calculation and
the vanishing in the target above the normal degree. -/
private def compareOnLift {X Y : TopCat.{0}} (τ₀ : X ⟶ X) (G : Set Y)
    (N₀ : Carrier τ₀ Y) (k : ℕ)
    (sq : ∀ x, τ₀ (τ₀ x) = x) (free : ∀ x, τ₀ x ≠ x)
    (A B : Operator (SignedSubspaceChains.deck τ₀ N₀.val.1 N₀.property) k (region τ₀ G N₀))
    (ev : ∀ σ : Simplex (TopCat.of N₀.val.1) 0,
      classOf _ k (atVertex A σ) = classOf _ k (atVertex B σ))
    (vanish : ∀ j : ℕ, k < j → IsZero (NormalChains.Group (region τ₀ G N₀) j)) :
    Comparison A B :=
  SignedNormalChainComparison.of_classes A B
    (TopCat.ext fun x => Subtype.ext (sq x.val))
    (fun x eq => free x.val (congrArg Subtype.val eq)) ev
    (fun j => vanish (k+j+1) (Nat.lt_succ_of_le (Nat.le_add_right k j)))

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

local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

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
local notation:max "linkDeck" l:arg =>
  SignedSubspaceChains.deck τ (N l).val.1 (N l).property
local notation:max "linkRegion" l:arg => region τ trueGood (N l)

include S in
/-- The small operator is pushed along the zero-polynomial inclusion. -/
abbrev linkedSmallPull (l : L) : Operator (linkDeck l) cDim (linkRegion l) :=
  NormalThomCoverCone.pull (c := cDim) (v₁ l) (commv₁ l)
    (move (c := cDim) (p₁ l) (ent₁ (getM l)))

include S in
/-- The full operator is pulled back to the linked sheet with the
identity on its full parameter region. -/
abbrev linkedLargePull (l : L) : Operator (linkDeck l) cDim (linkRegion l) :=
  NormalThomCoverCone.pull (c := cDim) (v₂ l) (commv₂ l)
    (move (c := cDim) (p₂ l) (ent₂ (getF l)))

local notation "entry₁" => linkedSmallPull (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "entry₂" => linkedLargePull (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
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

include S in
private abbrev linkedReadingOnSmall (l : L) (w : (smallN (getM l)).val.1) :
    NormalChains.Group (region τ smallGood (smallN (getM l))) cDim :=
  CostalkFlagProducts.value (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet)
    smallGood π₁ cDim prim₁ w.val (smallN (getM l)).val.2 (ne₁ (getM l) w)

include S in
private abbrev linkedReadingOnFull (l : L) (w : (fullN (getF l)).val.1) :
    NormalChains.Group (linkRegion l) cDim :=
  CostalkFlagProducts.value (X := TopCat.of X₂) (P := TopCat.of remaining)
    trueGood π₂ cDim prim₂ w.val (fullN (getF l)).val.2 (ne₂ (getF l) w)

local notation "onSmall" => linkedReadingOnSmall (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "onFull" => linkedReadingOnFull (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

/-- The link can land in a full room strictly larger than the matched
target. Push the value into this full region at the same lifted point. -/
theorem linked_value_square (l : L) (u : (N l).val.1) :
    (integral cDim).map (p₁ l) (onSmall l (v₁ l u)) = onFull l (v₂ l u) :=
  value_square_into (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
    (getM l) (N l).val.2 (land₁ l) (v₁ l u) (ne₂ (getF l) (v₂ l u))

/-- Push the small primitive into the region of the full label. The equality
holds on every singular vertex of the common cover. -/
theorem linked_vertex_read (l : L) (σ : Simplex (TopCat.of (N l).val.1) 0) :
    classOf _ cDim (atVertex (entry₁ l) σ)=classOf _ cDim (atVertex (entry₂ l) σ) := by
  exact evaluationAtVertex (c := cDim)
    (X := TopCat.of (N l).val.1) (Y := TopCat.of (smallN (getM l)).val.1)
    (Z := TopCat.of (fullN (getF l)).val.1) (P := region τ smallGood (smallN (getM l)))
    (Q := region τ trueGood (N l))
    (τ := SignedSubspaceChains.deck τ (N l).val.1 (N l).property)
    (υ := SignedSubspaceChains.deck τ (smallN (getM l)).val.1 (smallN (getM l)).property)
    (δ := SignedSubspaceChains.deck υ (fullN (getF l)).val.1 (fullN (getF l)).property)
    (v₁ l) (v₂ l) (commv₁ l) (commv₂ l)
    (p₁ l) (p₂ l) (TopCat.ext fun _ => rfl) (ent₁ (getM l)) (ent₂ (getF l))
    (onSmall l) (onFull l)
    (read₁ (getM l))
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (getF l))
    (linked_value_square (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l) σ

/-- The free deck action and vanishing above the normal degree extend
the actual vertex equality to the signed chain comparison. -/
def linkedVertex (l : L) : Comparison (entry₁ l) (entry₂ l) := by
  exact compareOnLift (X := TopCat.of X₁) (Y := TopCat.of remaining)
    τ trueGood (N l) cDim (fullFlip_squared full ν) (fullFlip_free full ν)
    (entry₁ l) (entry₂ l)
    (linked_vertex_read (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l)
    (off₂ (getF l))

end MatchedEnergyRoom

#print axioms MatchedEnergyRoom.linked_value_square
#print axioms MatchedEnergyRoom.linked_vertex_read
#print axioms MatchedEnergyRoom.linkedVertex
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
