import CriticalEmbedding.Coefficients.NativeLinkedRectangles
import CriticalEmbedding.Coefficients.RelativeCarrierAugmentation

/-! The linked labels resolve the original small relative pair. A prescribed
ambient neighborhood need not be visible from the loss locus alone. A
separate first rectangle bounds the entire resulting parameter room. -/

noncomputable section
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
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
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
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos D.name
      (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin (D.beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x D raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => deletedAmbientInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => (⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (continuous_subtype_val.comp continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q B U V => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "roomCenterEnergy" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR roomCenterEnergy
local notation "eL" => hemi roomCenterEnergy
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier (EnergySliceProductCharts.small H) (EnergySliceProductCharts.big H) f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood (EnergySliceProductCharts.small H) src)
local notation "Bl" => Subtype.val (neighborhood (EnergySliceProductCharts.big H) j₀)
local notation "rS" => realized eS (smallBadᶜ) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → (smallBadᶜ)) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => Subtype.val (Prod.fst (Subtype.val w)),
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,smallBadᶜ)))
local notation "π₂" => fullEnergyCarrierFoot (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))

variable (P₀ : (t : Disc) → EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))
open NestedCarrierResolution
local notation "atE" t => Prod.fst (Subtype.val (Subtype.val (t : Disc)))
local notation "chartE" => (fun t : Disc => hemi (atE t))
local notation "coords" => (fun t : Disc => EnergyOrientationPatch.coord (P₀ t))
local notation "guards" => fullEnergyRoomGuard (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullRoom" => RealizedAtlas.room remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => Prod.fst (Subtype.val w),continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames


local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

def smallParameterRooms : L →o Set (smallBadᶜ) :=
  ⟨fun w => (smallN (getM w)).val.2,fun _ _ h => ((smallN).monotone ((getM).monotone h)).2⟩

local notation "R₁" => smallParameterRooms (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀

/-- The containing full label can be selected first. Then the entire
small rectangle, including its regular points, lies in the
specified ambient neighborhood. -/
theorem bounded_link (v : smallDisc) (U : Set (smallBadᶜ)) (near : U∈𝓝 v.val) :
    ∃ l : L,v.val∈interior (R₁ l) ∧ R₁ l⊆U := by
  let t : Disc := fDisc v
  let kept := (isClosed_energyExceptional (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R metric
    hn inj η frames hR hf hs).isOpen_compl
  obtain ⟨j,atJ,here,_⟩ := RealizedAtlas.box_in_neighborhood remaining trueGood chartE coords guards
    (fun t : Disc => t.val) (fun _ => ⟨mem_univ _,mem_univ _⟩)
    (fun t => Prod.ext (energyChart_center R hR (atE t)) rfl) kept
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR P₀) t univ univ_mem
  let i : Idx := atRoot (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    v ⟨U,near⟩ ⟨fullRoom j,mem_interior_iff_mem_nhds.mp here⟩
  let w : X₁ := ⟨(v,⟨ν v,twoSheets false⟩),rfl⟩
  have both := supports_at_center (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames i w rfl
  have inc : (F i).large.val.2⊆fullRoom j := both.2.2.2
  have mk := center_mark (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames i
  have addr : i.markChart=(full).atPoint ((μ) t) := congrArg (full).atPoint mk.symm
  let l : L := ⟨(i,j),inc,fun q hq => by
    rw [addr]
    simpa only [atJ] using fullEnergyRoom_mark (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ j q (inc hq)⟩
  have hit : v∈feet i := mem_of_mem_nhds both.1
  exact ⟨l,mem_interior_iff_mem_nhds.mpr ((regions_near (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames i v hit).1),both.2.2.1⟩

theorem linked_target_lower : RelativeCarrierResolution.BadLower smallGood R₁ := by
  classical
  intro J v U near hits
  obtain ⟨a,atA,inU⟩ := bounded_link (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames P₀ v U near
  let w : X₁ := ⟨(v,⟨ν v,twoSheets false⟩),rfl⟩
  have all (l : L) (hl : l∈insert a J) : πD w∈feet (getM l) := by
    have hr : v.val∈R₁ l := by
      rcases Finset.mem_insert.mp hl with eq|old
      · exact eq.symm ▸ interior_subset atA
      · exact hits l old
    exact ⟨hr,small_saturated (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ l v hr⟩
  obtain ⟨label,atB,_,below⟩ := linked_finite_lower (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames P₀ (insert a J) w univ univ_mem all
  have loss : v∈feet (getM label) := interior_subset atB
  have ne := (regions_near (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    (getM label) v loss).1
  exact ⟨label,mem_interior_iff_mem_nhds.mpr ne,((R₁).monotone (below a (Finset.mem_insert_self _ _))).trans inU,
    fun l hl => below l (Finset.mem_insert_of_mem hl)⟩

theorem linked_target_augmentation (k : ℕ) : IsIso (HomologicalComplex.homologyMap
    (RelativeCarrierResolution.nativeAugmentation smallGood R₁) k) := by
  have op : IsOpen smallGood := by
    simpa only [compl_compl] using (retained_discriminants_closed (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R
      metric inj η frames hR hf hs).1.isOpen_compl
  exact RelativeCarrierResolution.native_augmentation_isIso smallGood R₁ op
    (linked_target_lower (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.smallParameterRooms
#print axioms MatchedEnergyRoom.bounded_link
#print axioms MatchedEnergyRoom.linked_target_lower
#print axioms MatchedEnergyRoom.linked_target_augmentation
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

