import CriticalEmbedding.Coefficients.FullEnergySheetEvaluation

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option maxErrors 20
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false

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
local notation "Angles" => Torus (n/20)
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
-- Some maps use the explicit symmetric square, others its bundle fiber.
-- Keep the model instances without registering square topology for every type.
private abbrev operatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev operatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) :=
  inferInstance
private abbrev operatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) :=
  inferInstance
end StressFiberNorms
attribute [local instance] operatorModelNorm operatorModelSpace operatorModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol
open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "cDim" => (n+1-n/20)
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H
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
local notation "full" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution
local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "deckFull" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)
local notation "keptOpen" => normalRoomOpen (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains
local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))
local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h
variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "prim" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
local notation:max "liftedRoom" i:max => (Set.preimage foot (normalRooms i))
local notation:max "X₀" i:max => TopCat.of (liftedRoom i)
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (liftedRoom i) (Subtype.property (carrier i))
attribute [local instance 2300] operatorColumnInner
set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
local notation:max "baseIndex" j:max => normalRoomBase (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H j
local notation:max "domainAt" j:max => normalRoomInside (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j
local notation:max "chartData" j:max => normalRoomSignedSheet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S j
local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

-- Compare the moved vertex with a prescribed local class before
-- specializing the rectangle to the energy chart and its coefficient group.
section
open FlagStarRows.ClosedIncidence
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
-- Convert the neighborhood pair to the flag region on an arbitrary
-- carrier. The conversion needs neither the residual chart nor its inverse.
section CarrierReadings
variable {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P)
  (N : NestedNormalFlags.Carrier τ P) (k : ℕ)

private theorem normalCarrierAway
    (away : ∀ m : ℕ, m ≠ k → IsZero (NormalChains.Group (neighborhoodPair G N.val.2) m)) :
    ∀ m : ℕ, m ≠ k → IsZero (NormalChains.Group (NestedNormalFlags.region τ G N) m) :=
  away

variable (number : localGroup G N.val.2 k ≃+ ℤ) (signs : C(TopCat.of N.val.1,Sheet))
  (prod₀ : NormalMovedProduct G N.val.2 k number (SignedSubspaceChains.deck τ N.val.1 N.property) signs)

private def normalCarrierOperator :
    Operator (SignedSubspaceChains.deck τ N.val.1 N.property) k (NestedNormalFlags.region τ G N) :=
  prod₀.mapOp

-- Keep the pointwise reading as a single law until the residual chart
-- and its ambient pair have been fixed.
private abbrev normalVertexAt
    (p : X → P) (ν : ∀ x, costalk G (p x) k)
    (nh : ∀ w : N.val.1, N.val.2 ∈ 𝓝 (p w.val))
    (op : Operator (SignedSubspaceChains.deck τ N.val.1 N.property) k (NestedNormalFlags.region τ G N))
    (σ : Simplex (TopCat.of N.val.1) 0) : Prop :=
    let w := CostalkFlagProducts.vertexPoint σ
    classOf _ k (atVertex op σ) = (ν w.val).val ⟨N.val.2,nh w⟩

private abbrev normalVertexLaw
    (p : X → P) (ν : ∀ x, costalk G (p x) k)
    (nh : ∀ w : N.val.1, N.val.2 ∈ 𝓝 (p w.val))
    (op : Operator (SignedSubspaceChains.deck τ N.val.1 N.property) k (NestedNormalFlags.region τ G N)) : Prop :=
  ∀ σ : Simplex (TopCat.of N.val.1) 0,
    normalVertexAt τ G N k p ν nh op σ

private theorem normalCarrierVertex
    (p : X → P) (ν : ∀ x, costalk G (p x) k)
    (nh : ∀ w : N.val.1, N.val.2 ∈ 𝓝 (p w.val))
    (read : NormalSignedValue (X := X) (P := P) G p k ν N.val.2 N.val.1 nh number signs) :
    normalVertexLaw τ G N k p ν nh (normalCarrierOperator τ G N k number signs prod₀) :=
  fun σ =>
  let w := CostalkFlagProducts.vertexPoint σ
  prod₀.vertex σ ((ν w.val).val ⟨N.val.2,nh w⟩) (read.atPoint w)
end CarrierReadings

private abbrev normalFixedTangent {X Y : TopCat.{0}} (τ : X ⟶ X) (t : X ⟶ Y) : Prop :=
  ∀ w, t (τ w) = t w

-- Restrict the deck identity before inserting the residual coordinates.
private theorem normalBaseDeck {X P Y : TopCat.{0}}
    (τ : X ⟶ X) (p : X ⟶ P) (same : ∀ x, p (τ x) = p x)
    (A : Set X) (inv : SignedExcision.Invariant τ A)
    (tangent : TopCat.of A ⟶ Y)
    (respects : ∀ u v : A, p u.val = p v.val → tangent u = tangent v) :
    normalFixedTangent (SignedSubspaceChains.deck τ A inv) tangent :=
  fun w => respects (SignedSubspaceChains.deck τ A inv w) w (same w.val)

-- Build the edge comparisons once and use these exact comparisons in
-- every stage, before specializing the carrier to the energy rectangles.
private structure NormalFlagExtension {X P : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (G : Set P) (N : I →o NestedNormalFlags.Carrier τ P) (k : ℕ)
    (op : ∀ j : I, Operator (SignedSubspaceChains.deck τ (N j).val.1 (N j).property)
      k (NestedNormalFlags.region τ G (N j))) where
  edges : ∀ i j : I, ∀ h : i ≤ j,
    Comparison (upperEdge τ G N op h) (lowerEdge τ G N op h)
  stages : ∀ r : ℕ, Stage τ G N r (k+r) (parity r)

private theorem normalCalibrateVertices {X P : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (G : Set P) (p : X ⟶ P) (k : ℕ) (ν : ∀ x, costalk G (p x) k)
    (N : I →o NestedNormalFlags.Carrier τ P)
    (nh : ∀ j (w : (N j).val.1), (N j).val.2 ∈ 𝓝 (p w.val))
    (op : ∀ j : I, Operator (SignedSubspaceChains.deck τ (N j).val.1 (N j).property)
      k (NestedNormalFlags.region τ G (N j)))
    (vertices : ∀ j : I, normalVertexLaw τ G (N j) k (fun x => p x) ν (nh j) (op j)) :
    CostalkFlagProducts.Calibrated τ G p k ν N nh op :=
  fun j σ => vertices j σ

private def normalExtendFlags {X P : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (G : Set P) (p : X ⟶ P) (k : ℕ) (ν : ∀ x, costalk G (p x) k)
    (N : I →o NestedNormalFlags.Carrier τ P)
    (nh : ∀ j (w : (N j).val.1), (N j).val.2 ∈ 𝓝 (p w.val))
    (op : ∀ j : I, Operator (SignedSubspaceChains.deck τ (N j).val.1 (N j).property)
      k (NestedNormalFlags.region τ G (N j)))
    (actual : CostalkFlagProducts.Calibrated τ G p k ν N nh op)
    (sq : ∀ w, τ (τ w) = w) (free : ∀ w, τ w ≠ w)
    (away : ∀ j : I, ∀ m : ℕ, k < m → IsZero (NormalChains.Group (NestedNormalFlags.region τ G (N j)) m)) :
    NormalFlagExtension τ G N k op :=
  let edge₀ := CostalkFlagProducts.edge τ G p k ν N nh op actual sq free away
  ⟨edge₀, filtration τ G N sq free op edge₀ away⟩

end

variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "j₀" => (baseIndex i)
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => normalRooms i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

local notation "roomData" => normalEnergyRectangle (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "roomNum" => fullRoomNumeric (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "nr" => (fun (j : Idx) (w : liftedRoom j) => nearZ j (π₀ j w) (Subtype.property w))
local notation "point₀" => (fun u : Lift => u.val.1.val)


section
attribute [local irreducible] normalEnergyRectangle

def fullRoomTangent : X₀ i ⟶ TopCat.of (ResidualHomologyPatch.Base (F := (H j₀).germ.residual) (a := origin j₀) i.radii.s) :=
  (roomData).tangent (X := TopCat.of Lift) foot (liftedRoom i) (fun w => w.property)


local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
private theorem normalRoomTangent_deck : normalFixedTangent (τ₀ i) base₀ := by
  unfold fullRoomTangent
  exact normalBaseDeck (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull foot
    (normalRoomFoot_deck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    (liftedRoom i) (carrier i).property _
    ((roomData).tangent_eq (X := TopCat.of Lift) foot (liftedRoom i) (fun v => v.property))

local notation "tangentDeck" => normalRoomTangent_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i

local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i

include S in
private def normalEnergyProduct :
    NormalMovedProduct trueGood V₀ cDim roomNum (τ₀ i) (χ i) := by
  unfold fullRoomNumeric fullRoomSheet
  exact (roomData).rect.enter (X := X₀ i) (τ₀ i) base₀ (chartData i).sheet tangentDeck (chartData i).deck

attribute [local irreducible] normalEnergyProduct

local notation "roomProduct" => normalEnergyProduct (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i


include S in
def fullRoomOperator : Operator (τ₀ i) cDim (NestedNormalFlags.region deckFull trueGood (carrier i)) :=
  normalCarrierOperator (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull trueGood (carrier i) cDim roomNum (χ i) roomProduct

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S


set_option backward.isDefEq.respectTransparency true in
private theorem normalRoomVertexLaw :
    normalVertexLaw (X := TopCat.of Lift) (P := TopCat.of remaining)
      deckFull trueGood (carrier i) cDim (fun x => foot x) prim (nr i) (entry i) :=
  by
    have start := normalCarrierVertex (X := TopCat.of Lift) (P := TopCat.of remaining)
      deckFull trueGood (carrier i) cDim roomNum (χ i) roomProduct
    have forPoint := start (fun x => foot x) prim (nr i)
    have counted := (normalRoomSheetNumber (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)
    have law := forPoint counted
    unfold fullRoomOperator
    exact law

set_option backward.isDefEq.respectTransparency true in
theorem fullEnergyRoom_vertex_read (σ : Simplex (X₀ i) 0) :
    normalVertexAt (X := TopCat.of Lift) (P := TopCat.of remaining)
      deckFull trueGood (carrier i) cDim point₀ prim (nr i) (entry i) σ :=
  normalRoomVertexLaw (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i σ

theorem fullRoom_off_degree (k : ℕ) (neq : k≠cDim) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  normalCarrierAway (X := TopCat.of Lift) (P := TopCat.of remaining)
    deckFull trueGood (carrier i) cDim (roomData).rect.away k neq

theorem fullRoom_off (k : ℕ) (high : cDim<k) :
    IsZero (NormalChains.Group (NestedNormalFlags.region deckFull trueGood (carrier i)) k) :=
  fullRoom_off_degree (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i k high.ne'

end

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

local notation "off" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H

section
attribute [local irreducible] fullRoomOperator

theorem fullRoom_calibrated :
    CostalkFlagProducts.Calibrated deckFull trueGood foot cDim prim carrier nr entry :=
  normalCalibrateVertices (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
    deckFull trueGood foot cDim prim carrier nr entry
    (normalRoomVertexLaw (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S)

private def normalRoomFlags :
    NormalFlagExtension (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
      deckFull trueGood carrier cDim entry :=
  normalExtendFlags (X := TopCat.of Lift) (P := TopCat.of remaining) (I := Idx)
    deckFull trueGood foot cDim prim carrier nr entry
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S)
    (fullFlip_squared full μ) (fullFlip_free full μ) off

attribute [local irreducible] normalRoomFlags
local notation "flagData" => normalRoomFlags (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S

def fullRoom_edges (j : Idx) (ij : i≤j) : Comparison
    (upperEdge deckFull trueGood carrier entry ij) (lowerEdge deckFull trueGood carrier entry ij) :=
  (flagData).edges i j ij

include S in
def fullEnergyNormalFiltration : (r : ℕ) → Stage deckFull trueGood carrier r (cDim+r) (parity r) :=
  (flagData).stages

end

#print axioms normalRoomTangent_deck
#print axioms fullRoomTangent
#print axioms fullRoomOperator
#print axioms fullEnergyRoom_vertex_read
#print axioms fullRoom_off_degree
#print axioms fullRoom_off
#print axioms fullRoom_calibrated
#print axioms fullRoom_edges
#print axioms fullEnergyNormalFiltration

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
