import CriticalEmbedding.Coefficients.NativeLinkedRoomLabels
import CriticalEmbedding.Coefficients.NativeMatchedSlicePrimitives
import CriticalEmbedding.Coefficients.RealizedPrimitiveEvaluation
import CriticalEmbedding.Coefficients.PrimitiveSheetCoordinates

/-! The two sheets of a linked zero-polynomial room carry the generators
of its integral normal costalk. The tangent coordinates and the comparison
of pairs use the same realized rectangle as the primitive evaluation. -/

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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

namespace MatchedEnergyRoom

private def movePrimitive {B : Type*} (A : B → Type*) [∀ b,AddCommGroup (A b)] {i j : B}
    (eq : i=j) (v : IntegralOrientationCover.Primitive (A i)) : IntegralOrientationCover.Primitive (A j) :=
  ⟨Eq.ndrec (motive := A) v.val eq,by cases eq; exact v.property⟩

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches
  ResidualHomologyPatch IntegralOrientationCover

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
    (k : ℕ) (x : Primitive (costalk G q k)) (y : costalk G q k) (eqv : x.val = y)
    (around : realized e W (neighborhood H i).val ∈ 𝓝 q) :
    ∃ r : localGroup G (realized e W (neighborhood H i).val) k ≃+ ℤ,
      r (y.val ⟨_,around⟩) = 1 := by
  let v := RealizedPrimitiveEvaluation.onRoom H U good e W G i src kept agree q hq bad k x
  have hv : v.val = y.val ⟨_,around⟩ :=
    (RealizedPrimitiveEvaluation.onRoom_read H U good e W G i src kept agree q hq bad k x).trans
      (congrArg (fun z : costalk G q k => z.val ⟨_,around⟩) eqv)
  obtain ⟨r,hr⟩ := v.property
  exact ⟨r,(congrArg r hv.symm).trans hr⟩

end MatchedEnergyRoom

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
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
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)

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
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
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

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => calibrationSmallFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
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

/-- The marked lift is the full tangent ball times the two orientation sheets. -/
def smallTangentSheet : Xloc ≃ₜ tan × Sheet :=
  (sheetIso).trans ((baseIso).prodCongr (Homeomorph.refl _))

local notation "chart" => smallTangentSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l

theorem smallTangentSheet_flip (w : Xloc) : chart (d₁ w)=((chart w).1,flip (chart w).2) := by
  let Q := ((baseIso).prodCongr (Homeomorph.refl Sheet))
  exact congrArg Q (PrimitiveSheetCoordinates.markedCoordinates_flip full ν (MatchedEnergyRoom.markChart T) locS sat w)

local notation "slice" => sliceOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

-- The small parameter region is a neighborhood by the original room
-- refinement. This does not require a choice of a calibrated operator.
private theorem linkedSheetNear (w : Xloc) : (smallN T).val.2 ∈ 𝓝 (π₁ w.val) :=
  (regions_near (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T
    w.val.val.1 w.property).1

local notation "ne₁" => linkedSheetNear (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "Lclass" => NormalChains.Group (region τ smallGood (smallN T)) cDim
local notation "ptClass" => (fun w : Xloc => CostalkFlagProducts.value smallGood π₁ cDim prim₁ (Subtype.val w) (Prod.snd (Subtype.val (smallN T))) (ne₁ w))

/-- Pull the chosen marked primitive back along the physical slice isomorphism. -/
def actualSmallGenerator (w : X₁) : Primitive (costalk smallGood (π₁ w) cDim) :=
  let y : X₂ := φ w
  let t := @movePrimitive Mk (fun v : Mk => ↥(Orientation v))
    (fun v : Mk => AddSubgroup.toAddCommGroup (Orientation v)) _ _ y.property.symm ((full).primitive y.val.2)
  RealizedPrimitiveEvaluation.image (slice w).symm
    (RealizedPrimitiveEvaluation.image (S.coefficient y.val.1) t)

local notation "generator" => actualSmallGenerator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem actualSmallGenerator_val (w : X₁) : (generator w).val=prim₁ w := rfl

private theorem small_matches (u : EnergyTangentProduct (a).val) (hp : u∈Bs) (kept : (eS) u∈retainedZeroSet) :
    (⟨(eS) u,kept⟩ : ↥retainedZeroSet)∈smallGood ↔ u∈g₀ :=
  ⟨And.right,fun v => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
      ((eS) u) 0 kept).1,v⟩⟩

local notation "actual_match" => small_matches (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l
local notation "srcS" => (show Bs⊆(eS).source from fun _ _ => mem_univ _)

/-- The original split pair maps isomorphically onto this linked small region. -/
def linkedSmallRectangleIso :
    originalPair (H₀).small g₀ (RadiusPair.s src) (RadiusPair.r src) ≅ region τ smallGood (smallN T) :=
  RealizedRoomReadings.rectangleIso (EnergySliceProductCharts.small H₀) g₀ eS retainedZeroSet smallGood
    src srcS (EnergySliceProductCharts.Realization.keepSmall (MatchedEnergyRoom.boxes T)) actual_match

theorem small_class_primitive (w : Xloc) : ∃ e : Lclass ≃+ ℤ,e (ptClass w)=1 := by
  exact linkedRoomPrimitive (H₀).small g₀ (H₀).source_good eS retainedZeroSet smallGood
    src srcS (MatchedEnergyRoom.boxes T).keepSmall actual_match (π₁ w.val)
    w.property.1 w.val.val.1.property cDim (generator w.val) (prim₁ w.val)
    (actualSmallGenerator_val (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w.val)
    (ne₁ w)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.smallTangentSheet
#print axioms MatchedEnergyRoom.smallTangentSheet_flip
#print axioms MatchedEnergyRoom.actualSmallGenerator
#print axioms MatchedEnergyRoom.actualSmallGenerator_val
#print axioms MatchedEnergyRoom.linkedSmallRectangleIso
#print axioms MatchedEnergyRoom.small_class_primitive
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
