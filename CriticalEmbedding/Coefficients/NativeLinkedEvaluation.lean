import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.NativeLinkedRectangles
import CriticalEmbedding.Coefficients.NestedEvaluationNaturality
import CriticalEmbedding.Coefficients.NativeRetainedPairPresentation

/-! The two global evaluations of the common zero-polynomial resolution.
The target of each flag is the all-polynomial rectangle on its last
label. The two vertex maps read the very same primitive of the actual
retained energy costalk at each point of the lifted original zero locus. -/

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


local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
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

namespace MatchedEnergyRoom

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
local notation "sys₁" => calibratedSmallSystem D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "sys₂" => NestedFlagTransport.elected υ trueGood fullN
  (fullFlip_squared full μ) (fullFlip_free full μ) ent₂ rs₂ off₂

def comparisonNodes : L →o Carrier τ (TopCat.of remaining) where
  toFun l := ⟨((smallN (getM l)).val.1,(fullN (getF l)).val.2),(smallN (getM l)).property⟩
  monotone' i j ij := ⟨((smallN).monotone ((getM).monotone ij)).1,((fullN).monotone ((getF).monotone ij)).2⟩

local notation "N" => comparisonNodes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "id₁" => (𝟙 (TopCat.of X₁))
local notation "id₂" => (𝟙 (TopCat.of remaining))
local notation "comm₁" => (show τ ≫ id₁=id₁ ≫ τ from by simp only [Category.comp_id,Category.id_comp])
local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)
local notation "pres" => (show MapsTo inclP smallGood trueGood from fun _ h => h)
local notation "pres₂" => (show MapsTo id₂ trueGood trueGood from fun _ h => h)
local notation "send₁" => (fun (l : L) => (show MapsTo id₁ (Prod.fst (Subtype.val (N l))) (Prod.fst (Subtype.val (smallN (getM l)))) from fun _ h => h))
local notation "send₂" => (fun (l : L) => (show MapsTo φ (Prod.fst (Subtype.val (N l))) (Prod.fst (Subtype.val (fullN (getF l)))) from
  fun _ h => (And.left (Subtype.property l)) (MatchedNormalCarriers.Rooms.parameter_maps (F (getM l)) (And.left h))))
local notation "land₁" => (fun (l : L) => (show MapsTo inclP (Prod.snd (Subtype.val (smallN (getM l)))) (Prod.snd (Subtype.val (N l))) from
  fun _ h => (And.left (Subtype.property l)) (MatchedNormalCarriers.Rooms.parameter_maps (F (getM l)) h)))
local notation "land₂" => (fun (l : L) => (show MapsTo id₂ (Prod.snd (Subtype.val (fullN (getF l)))) (Prod.snd (Subtype.val (N l))) from fun _ h => h))
open NestedFlagTransport SignedNormalTotalHomotopy
local notation "v₁" => onCover τ N τ smallN getM id₁ send₁
local notation "v₂" => onCover τ N υ fullN getF φ send₂
local notation "commv₁" => onCover_deck τ N τ smallN getM id₁ comm₁ send₁
local notation "commv₂" => onCover_deck τ N υ fullN getF φ comm₂ send₂
local notation "p₁" => parameterArrow τ trueGood N τ smallGood smallN getM inclP pres land₁
local notation "p₂" => parameterArrow τ trueGood N υ trueGood fullN getF id₂ pres₂ land₂
local notation "entry₁" => (fun (l : L) => pull (v₁ l) (commv₁ l) (move (p₁ l) (ent₁ (getM l))))
local notation "entry₂" => (fun (l : L) => pull (v₂ l) (commv₂ l) (move (p₂ l) (ent₂ (getF l))))
local notation "ne₁" => small_sheet_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

theorem linked_vertex_read (l : L) (σ : Simplex (TopCat.of (N l).val.1) 0) :
    classOf _ cDim (atVertex (entry₁ l) σ)=classOf _ cDim (atVertex (entry₂ l) σ) := by
  rw [pull_vertex,pull_vertex,move_vertex,move_vertex]
  let smallSimplex := post (v₁ l) σ
  let d' := post (v₂ l) σ
  let u := vertexPoint σ
  have atS : vertexPoint smallSimplex=v₁ l u := by simp only [smallSimplex,vertexPoint,post_map] <;> rfl
  have atL : vertexPoint d'=v₂ l u := by simp only [d',vertexPoint,post_map] <;> rfl
  have hr := small_reads D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
    (getM l) smallSimplex
  have hl := fullEnergyRoom_vertex_read D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
    P₀ S (getF l) d'
  have idP : p₂ l=𝟙 (region τ trueGood (N l)) := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro z <;> rfl
  change (integral cDim).map (p₁ l) (classOf _ cDim (atVertex (ent₁ (getM l)) smallSimplex))=
    (integral cDim).map (p₂ l) (classOf _ cDim (atVertex (ent₂ (getF l)) d'))
  rw [hr,hl,idP,Functor.map_id]
  have near : (N l).val.2∈𝓝 (π₂ (φ u.val)) :=
    mem_interior_iff_mem_nhds.mp (RealizedAtlas.open_core remaining trueGood chartE coords guards (getF l)
      (send₂ l u.property) ((φ u.val).val.1.property))
  have eq := image_value smallGood π₁ cDim prim₁ trueGood π₂ prim₂ φ inclP (fun _ => rfl) pres
    (slice_pushes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (smallN (getM l)).val.2 (N l).val.2 (land₁ l) u.val (ne₁ (getM l) (v₁ l u)) near
  simpa only [atS,atL] using eq

def linkedVertex (l : L) : Comparison (entry₁ l) (entry₂ l) := by
  apply of_classes _ _ (TopCat.ext fun u => Subtype.ext (fullFlip_squared full ν u.val))
    (fun u eq => fullFlip_free full ν u.val (congrArg Subtype.val eq))
    (linked_vertex_read D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S l)
  exact fun k => off₂ (getF l) _ (by omega)

local notation "vert" => linkedVertex D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S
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
    (fun l k high => off₂ (getF l) k high) entry₁ entry₂ (fun _ _ => rfl) (fun _ _ => rfl) vert
  have smallEq := NestedEvaluationNaturality.chain_square τ trueGood τ smallGood N smallN getM id₁ comm₁
    inclP pres send₁ land₁ sys₁
  have largeEq := NestedEvaluationNaturality.chain_square τ trueGood υ trueGood N fullN getF φ comm₂
    id₂ pres₂ send₂ land₂ sys₂
  have ident : idPair=𝟙 (TopPair.ofSubset trueGood) := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro w <;> rfl
  rw [ident,NormalCycleTruncation.pairMap_id,Category.comp_id] at largeEq
  exact smallEq ▸ largeEq ▸ H₀

theorem linked_homology_square (k : ℕ) :
    HomologicalComplex.homologyMap (tSmall ≫ smMap ≫ pushP) k=
      HomologicalComplex.homologyMap (tLarge ≫ lgMap) k :=
  (linked_chain_homotopy D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
    P₀ S).homologyMap_eq k

theorem actual_pair : slicePair=retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro q <;> rfl

theorem original_linked_square (k : ℕ) :
    HomologicalComplex.homologyMap tSmall k ≫ HomologicalComplex.homologyMap smMap k ≫
        HomologicalComplex.homologyMap (NormalCycleTruncation.pairMap (c := cDim)
          (retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R)) k=
      HomologicalComplex.homologyMap tLarge k ≫ HomologicalComplex.homologyMap lgMap k := by
  rw [←actual_pair (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R]
  simpa only [HomologicalComplex.homologyMap_comp] using
    linked_homology_square D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀ S k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.linked_chain_homotopy
#print axioms MatchedEnergyRoom.linked_homology_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
