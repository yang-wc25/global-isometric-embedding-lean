import CriticalEmbedding.Coefficients.NativeMatchedRectangles
import CriticalEmbedding.Coefficients.MatchedNormalCarriers

/-! The directed diagram of matched original zero-polynomial and full
energy rectangles, with both mark-cover domains. Every physical root
admits a matched chart inside two prescribed original neighborhoods. -/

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

section AbstractRooms

open CategoryTheory CategoryTheory.Limits IntegralOrientationCover
  MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  FlagStarRows.ClosedIncidence NormalHomologyCostalk LocalRelativeHomology

private theorem coveredNearPoint {B I X : Type} [TopologicalSpace X] [TopologicalSpace B]
    {L : B → Type} [∀ b,AddCommGroup (L b)] (S : Atlas (ι := I) L)
    (i : I) (U : Set X) (m : C(X,B)) (w : Atlas.PullbackTotal S m)
    («near» : U ∈ 𝓝 w.val.1) (center : m w.val.1 ∈ S.domain i) :
    markedSet S i U m ∈ 𝓝 w := by
  have cont : Continuous (fun z : Atlas.PullbackTotal S m => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  exact inter_mem (cont.continuousAt «near»)
    ((m.continuous.comp cont).continuousAt ((S.opens i).mem_nhds center))

variable {B I D₁ D₂ X Y : Type} [TopologicalSpace B] [TopologicalSpace D₁] [TopologicalSpace D₂]
    [TopologicalSpace X] [TopologicalSpace Y] {L : B → Type} [∀ b,AddCommGroup (L b)]
    (S : Atlas (ι := I) L) (i : I) (j : C(D₁,D₂)) (m : C(D₂,B)) (p : D₁ → X) (q : D₂ → Y)

private def roomsOverMap (f : C(X,Y)) (U : Set X) (V : Set Y)
    (comp : ∀ z, f (p z) = q (j z)) (hit : MapsTo f U V) :
    Rooms (fullFlip S (m.comp j)) (fullFlip S m)
      (TopCat.ofHom (globalLift S (m.comp j) m j (fun _ => rfl))) (TopCat.ofHom f) where
  small := ⟨(markedSet S i (p ⁻¹' U) (m.comp j),U),invariant S i (p ⁻¹' U) (m.comp j)⟩
  large := ⟨(markedSet S i (q ⁻¹' V) m,V),invariant S i (q ⁻¹' V) m⟩
  cover_maps := by
    intro w hw
    change q (j w.val.1) ∈ V ∧ m (j w.val.1) ∈ S.domain i
    rw [← comp]
    exact ⟨hit hw.1,hw.2⟩
  parameter_maps := hit

private theorem supportsOverMap (cp : Continuous p) (cq : Continuous q) (x : D₁)
    (U : Set X) (V : Set Y) (N : Set X) (M : Set Y)
    (bounds : U ∈ 𝓝 (p x) ∧ U ⊆ N ∧ V ∈ 𝓝 (q (j x)) ∧ V ⊆ M)
    (mark : B) (read : (m.comp j) x = mark) (inChart : mark ∈ S.domain i)
    (w : Atlas.PullbackTotal S (m.comp j)) (here : w.val.1 = x) :
    markedSet S i (p ⁻¹' U) (m.comp j) ∈ 𝓝 w ∧
    markedSet S i (q ⁻¹' V) m ∈ 𝓝 (globalLift S (m.comp j) m j (fun _ => rfl) w) ∧
    U ⊆ N ∧ V ⊆ M := by
  have nearS : p ⁻¹' U ∈ 𝓝 w.val.1 := by
    rw [here]
    exact cp.continuousAt bounds.1
  have nearL : q ⁻¹' V ∈ 𝓝 (j w.val.1) := by
    rw [here]
    exact cq.continuousAt bounds.2.2.1
  have root : (m.comp j) w.val.1 ∈ S.domain i := by
    rw [here,read]
    exact inChart
  exact ⟨coveredNearPoint S i _ _ w nearS root,
    coveredNearPoint S i _ m (globalLift S (m.comp j) m j (fun _ => rfl) w) nearL root,
    bounds.2.1,bounds.2.2.2⟩

private theorem positiveRoomDegree (k : ℕ) : 0 < k+1-k/20 := by omega

private theorem realizedRoomOff {P Z T : Type} [TopologicalSpace T]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : P → Z} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
    (A : Set P) (good : ∀ v ∈ H.chart.source, v ∈ A ↔ (H.chart v).2 ≠ 0)
    (r : RadiusPair H) (e : OpenPartialHomeomorph P T) (W G : Set T)
    (src : (neighborhood H r).val ⊆ e.source)
    (keep : MapsTo e (neighborhood H r).val W)
    (overGood : ∀ v ∈ (neighborhood H r).val, v ∈ A ↔ e v ∈ G)
    (c : ℕ) (pos : 0 < c) (dim : Module.finrank ℝ Z = c) (k : ℕ) (above : c < k) :
    IsZero ((integral k).obj (neighborhoodPair ((Subtype.val : W → T) ⁻¹' G)
      (realized e W (neighborhood H r).val))) := by
  let ch := chartPair e src keep overGood
  have zero := NormalHomologyDegrees.original_off Z c pos dim k above.ne'
  have disk := NormalHomologyCostalk.model H A good r k
  exact IsZero.of_iso (IsZero.of_iso zero disk) ((integral k).mapIso ch.symm)

end AbstractRooms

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
local notation "inclD" => (⟨fDisc,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

structure MatchedEnergyRoom where
  center : smallDisc
  physical : Charts center
  first : Neighborhood center.val
  second : Neighborhood (inclP center.val)
  boxes : Real center physical first second
  markChart : Mk
  center_chart : physical.mark∈(full).domain markChart

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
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

/-- The four supports remember the actual cover domain and parameter
region on each side. Both horizontal arrows are the original ones. -/
def rooms : Rooms τ υ φ inclP :=
  roomsOverMap full T.markChart inclD μ (Subtype.val : smallDisc → ↥retainedZeroSet)
    (Subtype.val : Disc → ↥remaining) (inclP).hom rS rL (fun _ => rfl) maps

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem covered_near {B₁ I₁ X : Type} [TopologicalSpace X] [TopologicalSpace B₁]
    {L : B₁ → Type} [∀ b,AddCommGroup (L b)] (S : Atlas (ι := I₁) L)
    (i : I₁) (U : Set X) (m₀ : C(X,B₁)) (w : Atlas.PullbackTotal S m₀)
    («near» : U∈𝓝 w.val.1) (center : m₀ w.val.1∈S.domain i) :
    markedSet S i U m₀∈𝓝 w := by
  exact coveredNearPoint S i U m₀ w «near» center

theorem center_mark : ν p=(H).mark := by
  exact (mark_unique (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c R canonical (fDisc p) (H).mark (H).center_hit).symm

/-- The actual two marked supports are neighborhoods of each lift of
the selected root, and are bounded by the original requested rooms. -/
theorem supports_at_center (w : Atlas.PullbackTotal full ν) (here : w.val.1=p) :
    (F T).small.val.1∈𝓝 w ∧ (F T).large.val.1∈𝓝 (φ w) ∧
    (F T).small.val.2⊆T.first.val ∧ (F T).large.val.2⊆T.second.val := by
  exact supportsOverMap full T.markChart inclD μ (Subtype.val : smallDisc → ↥retainedZeroSet)
    (Subtype.val : Disc → ↥remaining) continuous_subtype_val continuous_subtype_val p
    rS rL T.first.val T.second.val
    (EnergySliceProductCharts.cofinal_rooms (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR p H T.first T.second T.boxes)
    (H).mark (center_mark (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T)
    T.center_chart w here

/-- A new member of the common flag index can be chosen at any
original retained root in arbitrarily prescribed rooms on both sides. -/
def atRoot (v : smallDisc) (U : Neighborhood v.val) (V : Neighborhood (inclP v.val)) : Z :=
  let B := (exists_energy_slice_product_charts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
    hf hs metric hn inj η frames v).some
  let C₀ := (EnergySliceProductCharts.realizes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
    hf hs metric hn inj η frames v B U V).some
  ⟨v,B,U,V,C₀,(full).atPoint B.mark,(full).contains B.mark⟩

theorem cofinal (w : Atlas.PullbackTotal full ν) (U : Neighborhood w.val.1.val)
    (V : Neighborhood (inclP w.val.1.val)) :
    ∃ i : Z,(F i).small.val.1∈𝓝 w ∧ (F i).large.val.1∈𝓝 (φ w) ∧
      (F i).small.val.2⊆U.val ∧ (F i).large.val.2⊆V.val := by
  let T₀ := atRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames w.val.1 U V
  exact ⟨T₀,supports_at_center (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
    hf hs metric hn inj η frames T₀ w rfl⟩

/-- Higher flag discrepancies vanish in the *realized* last
parameter room, by its original chart isomorphism to the normal disk. -/
theorem original_room_off (j : ℕ) (above : cDim<j) :
    IsZero (Group (NestedNormalFlags.region υ trueGood (F T).large) j) := by
  exact realizedRoomOff (H).big (good a) (H).target_good j₀ eL remaining ambientGood
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) T.boxes.keepLarge
    (fun y hy => ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩)
    cDim (positiveRoomDegree n) (H).dimension j above

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.cofinal
#print axioms MatchedEnergyRoom.original_room_off
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
