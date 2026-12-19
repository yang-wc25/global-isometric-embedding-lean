import CriticalEmbedding.Coefficients.NativeLinkedRoomLabels
import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
import CriticalEmbedding.Coefficients.CalibratedRectangleHomology
import CriticalEmbedding.Coefficients.NativeLinkedRoomPrimitives
import CriticalEmbedding.Coefficients.PrimitiveRectangleHomology

/-! The calibrated operator uses the independently constructed primitive and
rectangle isomorphism on the same linked small room. Its signed product
induces an isomorphism in every homological degree. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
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

namespace MatchedEnergyRoom

/-- Transfer a generator witness before expanding the physical costalk. -/
private theorem primitiveOfReading {G : Type*} [AddCommGroup G] {v w : G}
    (read : v = w) (primitive : ∃ r : G ≃+ ℤ, r w = 1) :
    ∃ r : G ≃+ ℤ, r v = 1 := by
  obtain ⟨r,hr⟩ := primitive
  exact ⟨r,(congrArg r read).trans hr⟩

private theorem linkedPositiveDegree (m : ℕ) : 0 < m+1-m/20 := by omega

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch IntegralOrientationCover SignedNormalChainComparison
  SingularSubdivision.Realization SignedSingular NormalChains LocalRelativeHomology


private theorem linkedRoomIso {V Y : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {F : V → Y} {a : V} {O : Set V}
    (H : ResidualCoordinates F a O) (G : Set V) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    (i : RadiusPair H) {P : TopPair.{0}} (R : originalPair H G i.s i.r ≅ P)
    {X : TopCat.{0}} (τ : X ⟶ X)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y = c)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet) (de : ∀ x,e (τ x)=((e x).1,IntegralOrientationCover.flip (e x).2))
    (A : Operator τ c P)
    (primitive : ∀ σ : Simplex X 0, ∃ r : NormalChains.Group P c ≃+ ℤ,
      r (classOf P c (atVertex A σ)) = 1)
    (k : ℕ) :
    IsIso (NormalProductHomology.induced A k) := by
  let b : Module.Basis (Fin c) ℝ Y := (Module.finBasis ℝ Y).reindex (finCongr dim)
  -- On this chart the deck map acts only on the sheet. Both its
  -- involution law and freeness follow without a separate lift calculation.
  have round : τ ≫ τ = 𝟙 X := by
    apply TopCat.ext
    intro w
    change τ (τ w) = w
    apply e.injective
    rw [de (τ w), de w]
    exact Prod.ext rfl (IntegralOrientationCover.flip_flip (e w).2)
  have free (w : X) : τ w ≠ w := by
    intro h
    have deck := de w
    rw [h] at deck
    exact IntegralOrientationCover.flip_ne (e w).2 (congrArg Prod.snd deck.symm)
  exact PrimitiveRectangleHomology.induced_isIso H G good i R τ round free c pos b e de
    A primitive k

section CalibratedRoom

open NestedNormalFlags MatchedNormalCarriers MatchedRoomEntryTransport

private abbrev Generates {X : TopCat.{0}} {τ : X ⟶ X} {P : TopPair.{0}} {c : ℕ}
    (A : Operator τ c P) : Prop :=
  ∀ σ : Simplex X 0, ∃ r : NormalChains.Group P c ≃+ ℤ,
    r (classOf P c (atVertex A σ)) = 1

private abbrev ProductIso {X : TopCat.{0}} {τ : X ⟶ X} {P : TopPair.{0}} {c : ℕ}
    (A : Operator τ c P) (k : ℕ) : Prop :=
  IsIso (NormalProductHomology.induced A k)

private abbrev TruncatedIso {X : TopCat.{0}} {τ : X ⟶ X} {P : TopPair.{0}} {c : ℕ}
    (A : Operator τ c P) (k : ℕ) : Prop :=
  IsIso (HomologicalComplex.homologyMap (NormalCycleTruncation.chainMap A) k)

private theorem truncatedIso_of_productIso {X : TopCat.{0}} {τ : X ⟶ X} {P : TopPair.{0}} {c : ℕ}
    (A : Operator τ c P) (k : ℕ) (iso : ProductIso A k) : TruncatedIso A k :=
  NormalCycleTruncation.chainMap_isIso A k iso

variable {d₀ : ReadingSquare}
local notation "nodes₀" => smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms

/-- Use the original packet selected by this specific calibration. -/
private abbrev smallEntryFromRead (_ : d₀.readA) (i : d₀.labels) := d₀.packetA.val i

private theorem generators_from_calibration (reads : d₀.readA) (i : d₀.labels)
    (point : ∀ w : (nodes₀ i).val.1,
       ∃ e : NormalChains.Group (region d₀.τ d₀.G (nodes₀ i)) d₀.k ≃+ ℤ,
         e (roomValue d₀.τ d₀.G d₀.p d₀.k d₀.u nodes₀ d₀.nearA i w) = 1) :
    Generates (smallEntryFromRead reads i) :=
  fun σ => primitiveOfReading (reads i σ) (point (CostalkFlagProducts.vertexPoint σ))

private theorem linkedRoomIso_of_reading (reads : d₀.readA) (i : d₀.labels)
    {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {F : V → Y} {a : V} {O : Set V}
    (H : ResidualCoordinates F a O) (G : Set V) (good : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
    (rad : RadiusPair H)
    (R : originalPair H G rad.s rad.r ≅ region d₀.τ d₀.G (nodes₀ i))
    (pos : 0 < d₀.k) (dim : Module.finrank ℝ Y = d₀.k)
    (e : TopCat.of ↥((nodes₀ i).val.1) ≃ₜ Base (F := F) (a := a) rad.s × Sheet)
    (de : ∀ x, e (SignedSubspaceChains.deck d₀.τ (nodes₀ i).val.1 (nodes₀ i).property x) =
      ((e x).1, IntegralOrientationCover.flip (e x).2))
    (prim : Generates (smallEntryFromRead reads i)) (k : ℕ) :
    ProductIso (smallEntryFromRead reads i) k :=
  linkedRoomIso H G good rad R (SignedSubspaceChains.deck d₀.τ (nodes₀ i).val.1 (nodes₀ i).property)
    d₀.k pos dim e de (smallEntryFromRead reads i) prim k

end CalibratedRoom

end MatchedEnergyRoom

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

private abbrev linkedModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedModelNorm linkedModelSpace linkedModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "except" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

open IntegralOrientationCover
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

-- Reuse the chart-space instances used by the rectangle and its
-- primitive generator, including the full tangent product.
set_option backward.isDefEq.respectTransparency true
set_option linter.unusedSectionVars false

attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
  (l : FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
set_option backward.isDefEq.respectTransparency false in
include l in
private abbrev homologyRoomOfLink : MatchedEnergyRoom (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames :=
  getM l

local notation "T" => homologyRoomOfLink (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "p₀" => MatchedEnergyRoom.center T
local notation "H₀" => MatchedEnergyRoom.physical T
local notation "a" => Subtype.val (Subtype.val p₀)
local notation "j₀" => EnergySliceProductCharts.Realization.target (MatchedEnergyRoom.boxes T)
local notation "N₀" => EnergySliceProductCharts.Realization.sourceBound (MatchedEnergyRoom.boxes T)
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p₀

private abbrev homologyRadius : RadiusPair (EnergySliceProductCharts.small H₀) :=
  carrier (EnergySliceProductCharts.small H₀) (EnergySliceProductCharts.big H₀) f₀ j₀ N₀

local notation "src" => homologyRadius (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "g₀" => ({v : EnergyTangentProduct (Subtype.val a) |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val a) v) 0 α)} :
  Set (EnergyTangentProduct (Subtype.val a)))

-- The carrier projects to a set of actual lifts. Give the projection
-- this type before using its subtype as an object of TopCat.
private abbrev linkedHomologySupport : Set (Atlas.PullbackTotal full ν) :=
  (smallN (getM l)).val.1

local notation "support₁" => linkedHomologySupport (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "Xloc" => TopCat.of ↥(support₁)
local notation "d₁" => SignedSubspaceChains.deck τ support₁ (smallN (getM l)).property
local notation "chart" => smallTangentSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "linkReading" => small_reads (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "entry" => smallEntryFromRead linkReading (getM l)
local notation "actualIso" => linkedSmallRectangleIso (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

/-- At every vertex of the lifted small sheet the calibrated operator reads
the class of the primitive pulled back from the full orientation cover. -/
theorem linked_small_vertex_primitive : Generates entry :=
  generators_from_calibration linkReading (getM l)
    (small_class_primitive (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l)

/-- The actual rectangle of the matched label and its tangent-sheet
coordinates give the integral homology isomorphism in every degree. -/
theorem linked_small_room_homology (k : ℕ) : ProductIso entry k := by
  exact linkedRoomIso_of_reading linkReading (getM l)
    (H₀).small g₀ (H₀).source_good src actualIso
    (linkedPositiveDegree n) (H₀).dimension chart
    (smallTangentSheet_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l)
    (linked_small_vertex_primitive (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S l) k

theorem linked_small_room_chain_isIso (k : ℕ) : TruncatedIso entry k :=
  truncatedIso_of_productIso entry k (linked_small_room_homology (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames P₀ S l k)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.smallTangentSheet
#print axioms MatchedEnergyRoom.smallTangentSheet_flip
#print axioms MatchedEnergyRoom.actualSmallGenerator
#print axioms MatchedEnergyRoom.actualSmallGenerator_val
#print axioms MatchedEnergyRoom.small_class_primitive
#print axioms MatchedEnergyRoom.linked_small_vertex_primitive
#print axioms MatchedEnergyRoom.linked_small_room_homology
#print axioms MatchedEnergyRoom.linked_small_room_chain_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
