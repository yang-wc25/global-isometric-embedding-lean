import CriticalEmbedding.Coefficients.NativeLinkedThomComparison
import CriticalEmbedding.Coefficients.FullEnergyRelativeAugmentation
import CriticalEmbedding.Coefficients.ElectedThomTotalComparison
import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz

/-! The same geometric normal classes give the two total Thom
isomorphisms. The full-room orientation and the linked small rooms are
selected from the original retained energy data. Their actual square
therefore proves the original pair comparison, including all degrees
needed for the path-space contraction. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x D raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => deletedAmbientInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "inclD" => (⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (continuous_subtype_val.comp continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q => EnergySliceProductCharts D raw z m ρ sf θ d ds δ C code ε x s c b R q
local notation "Real" q B U V => EnergySliceProductCharts.Realization D raw z m ρ sf θ d ds δ C code ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark D raw z m ρ sf θ d ds δ C code ε x s c b R
  hR hf hs metric η frames canonical
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace GlobalThom
open MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm D raw z m ρ sf θ d ds δ C code ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (smallBadᶜ) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → (smallBadᶜ)) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms D raw z m ρ sf θ d ds δ C code ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => Subtype.val (Prod.fst (Subtype.val w)),
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,smallBadᶜ)))
local notation "π₂" => fullEnergyCarrierFoot D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))

variable (P₀ : (t : Disc) → EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))
open NestedCarrierResolution
local notation "atE" t => Prod.fst (Subtype.val (Subtype.val (t : Disc)))
local notation "chartE" => (fun t : Disc => hemi (atE t))
local notation "coords" => (fun t : Disc => EnergyOrientationPatch.coord (P₀ t))
local notation "guards" => fullEnergyRoomGuard D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "JJ" => FullEnergyRoomIndex D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullRoom" => RealizedAtlas.room remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => Prod.fst (Subtype.val w),continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames


local notation "L" => FullLink D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "prim₁" => smallEnergyPrimitive D raw z m ρ sf θ d ds δ C code ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "prim₂" => fullEnergyPrimitive D raw z m ρ sf θ d ds δ C code ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₁" => calibratedSmall D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => fullRoomOperator D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "sys₂" => NestedFlagTransport.elected υ trueGood fullN
  (fullFlip_squared full μ) (fullFlip_free full μ) ent₂ rs₂ off₂


local notation "ls" => linkNodes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "roomS" => smallParameterRooms D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "N" => comparisonNodes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "neS" => small_sheet_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
local notation "footS" => (fun l : L => neS (getM l))
local notation "entryS" => (fun l : L => ent₁ (getM l))
local notation "roundS" => fullFlip_squared full ν
local notation "freeS" => fullFlip_free full ν
local notation "offS" => (fun l : L => small_off D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames (getM l))
open NestedFlagTransport SignedNormalTotalHomotopy ColorCarrier.RelativeDisks

local notation "edges" => linkedSmallEdges D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "smMap" => NestedThomEvaluation.chainMap τ smallGood ls roundS freeS entryS edges offS
local notation "lgMap" => NestedThomEvaluation.chainMap υ trueGood fullN (fullFlip_squared full μ)
  (fullFlip_free full μ) ent₂ rs₂ off₂

/-- The small total map uses the same calibrated entries on every linked
rectangle and the original open good subset of the retained sphere. -/
theorem small_total_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap smMap k) := by
  have openG : IsOpen smallGood := by
    simpa only [compl_compl] using (retained_discriminants_closed D raw z m ρ sf θ d ds δ C code ε x s c b R
      metric inj η frames hR hf hs).1.isOpen_compl
  have below : RelativeCarrierResolution.FillsBelow smallGood roomS cDim :=
    RelativeCarrierResolution.fillsBelow_of_localGroups smallGood roomS cDim
      (linked_small_room_off_below D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀)
  exact NestedThomTargetLifts.elected_evaluation_isIso τ smallGood ls roundS freeS entryS edges offS
    (fun l j => linked_small_room_chain_isIso (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S l j) openG
    (linked_target_lower D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀) below k

/-- The large total map includes every retained polynomial center. Its
local normal product is the very operator used by the linked square. -/
theorem large_total_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap lgMap k) := by
  exact NestedThomTargetLifts.elected_evaluation_isIso υ trueGood fullN
    (fullFlip_squared full μ) (fullFlip_free full μ) ent₂ rs₂ off₂
    (fun i j => fullRoomOperator_chain_isIso (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i j)
    (fullEnergyRelative_open D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullRoom_fills_below D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀) k

end GlobalThom

open HomologicalComplex ColorCarrier.RelativeDisks

/-- The original retained subset-pair arrow in exactly the shifted
range consumed by the native good-pair sequence. No local product,
comparison map or orientation choice is an additional input. -/
theorem original_retained_shifted_thom
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (k : ℕ) (bound : k≤n/20+1) :
    IsIso ((integral (cDim+k)).map (retainedSubsetPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R)) := by
  have oriented := exists_fullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hsol metric hn inj κ frames
  let P₀ := oriented.choose
  let S := oriented.choose_spec.some
  exact MatchedEnergyRoom.retained_from_total_evaluations (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hsol metric hn inj κ frames P₀ S k bound
    (GlobalThom.small_total_isIso (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hsol metric hn inj κ frames P₀ S k)
    (GlobalThom.large_total_isIso (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hsol metric hn inj κ frames P₀ S k)

/-- In every required native degree the same zero-polynomial pair map
is an integral homology isomorphism. The lower degrees use the original
subcritical vanishing and the others use the proved Thom comparison. -/
theorem original_native_good_pair_isIso
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (k : ℕ) (low : 2≤k) (high : k≤n+2) :
    IsIso ((integral k).map (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R)) := by
  by_cases small : k<cDim
  · exact (native_subcritical_relative (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol k small).2.2
  · apply native_good_pair_of_retained_subset (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R k
    have divBound : n/20≤n := Nat.div_le_self n 20
    have offset : k-cDim≤n/20+1 := by omega
    have restored : cDim+(k-cDim)=k := by omega
    have h := original_retained_shifted_thom (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
      metric hn inj κ frames hR hf hsol (k-cDim) offset
    simpa only [restored] using h

local notation "ZeroGood" => ({v : ambientGood | Prod.snd (Subtype.val v)=0})

/-- The original good zero slice has the required relative disk
contractions, and every endpoint has the same path-fiber sphere range. -/
theorem original_good_path_spheres
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    RelativeDiskContractions (n+1) ZeroGood ∧
      ∀ endpoint : ambientGood,SphereNullhomotopies (n+1) (PathFiber ZeroGood endpoint) := by
  exact original_good_path_spheres_of_comparison (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol
    (original_native_good_pair_isIso (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol)

#print axioms GlobalThom.small_total_isIso
#print axioms GlobalThom.large_total_isIso
#print axioms original_retained_shifted_thom
#print axioms original_native_good_pair_isIso
#print axioms original_good_path_spheres
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

