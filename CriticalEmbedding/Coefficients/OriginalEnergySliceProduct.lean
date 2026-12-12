import CriticalEmbedding.Coefficients.MarkedSliceProduct
import CriticalEmbedding.Coefficients.EnergyMarkedOrientation
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover

/-! The zero-polynomial slice in the original full energy matrix. Both
local Thom products use the very same full marked germ and the same
normal quotient of its true held equations. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem rootOfFailedRows {A X : Type*} (rows : A → Prop) (root : X → Prop)
    (chosen : X) (miss : ¬ ∀ a, rows a)
    (failure : (∃ w, root w) ↔ ∃ a, ¬ rows a)
    (reads : ∀ w, root w → w = chosen) : root chosen := by
  obtain ⟨w,hw⟩ := failure.mpr (not_forall.mp miss)
  exact (congrArg root (reads w hw)).mp hw

section SignedSlice
open CategoryTheory Set Function Filter SignedSingular NormalChains IntegralOrientationCover
  OriginalNormalProductComparison NormalGermChainCarriers SignedNormalChainComparison
  NormalHomologyCostalk ResidualHomologyPatch CostalkMapGerms LocalRelativeHomology
  FlagStarRows.ClosedIncidence SingularSubdivision.Realization

private def chosenSliceComparison {B : Type} [TopologicalSpace B] {L : B → Type}
  [grp : ∀ p, AddCommGroup (L p)] (S : IntegralOrientationCover.Atlas (ι := B) L) (i center : B)
  {P Q E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : P → E} {D : Q → F} {a : P} {b : Q} {O : Set P} {O' : Set Q}
  (H : ResidualCoordinates A a O) (J : ResidualCoordinates D b O') {U : Set P} {V : Set Q}
  (good : ∀ x∈H.chart.source,x∈U ↔ (H.chart x).2≠0)
  (other : ∀ x∈J.chart.source,x∈V ↔ (J.chart x).2≠0)
  (f : CostalkMapGerms.Germ U V a b) (target : RadiusPair J) (N : Neighborhood a)
  (reflects : ∀ x∈(neighborhood H (carrier H J f target N)).val,x∉U → f.f x∉V)
  (mark : C(TopCat.of {v : (neighborhood J target).val // v.val∉V},B)) (c : ℕ) (pos : 0<c)
  (dim : Module.finrank ℝ E=c) (dim' : Module.finrank ℝ F=c)
  (src : L center → costalk U a c) (dst : L center → costalk V b c)
  (same : ∀ w, f.push c (src w) = dst w) :=
  MarkedSliceProduct.compare_chosen_arrows S i H J good other f target N reflects mark c pos dim dim'
    (src ((S.read i center).symm 1)) (dst ((S.read i center).symm 1)) (same ((S.read i center).symm 1))

end SignedSlice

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
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)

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
private def sliceException : Set Sphere :=
  {v : Sphere | (v.val,(0 : Pol)) ∈ except}

private def sliceRegularAt : Set Sphere :=
  {a | (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range) ∧
    ∀ angle : Angles, Surjective (compression a.val (0 : Pol) angle)}

local notation "smallBad" => sliceException (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => sliceRegularAt (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R

abbrev energySliceDiscriminant : Set ↥((smallBad)ᶜ : Set Sphere) :=
  ((Subtype.val : ↥((smallBad)ᶜ : Set Sphere) → Sphere) ⁻¹' smallGood)ᶜ

private def sliceZeroGAt (a : Sphere) : Set (EnergyTangentProduct a.val) :=
  {v | ∀ α : Angles, Surjective (compression (energyHemisphereFamily R a.val v) (0 : Pol) α)}

private def sliceLargeGAt (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  good a

private theorem positiveSliceDegree (m : ℕ) : 0 < m+1-m/20 := by omega

variable (q : ↥(energySliceDiscriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))
local notation "centerEnergy" => q.val.val
local notation "Tg" => EnergyTangentProduct (Subtype.val centerEnergy)
local notation "zeroG" => sliceZeroGAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R centerEnergy
local notation "Par" => (Tg × Pol)
local notation "largeG" => sliceLargeGAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R centerEnergy
local notation:max "Eqs" basis:arg pivot:arg fr:arg => spherePolynomialEquation (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) «D» raw z sf ds x s c b R centerEnergy basis pivot fr
local notation "atRow" => originalReadAt (n := n) (M := M) (lo := lo) (hi := hi) x b s

-- Resolve the product instances on a free sphere point before the
-- residual charts and their dependent discriminant proofs enter the goal.

private abbrev tangentSpaceNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev productSpaceNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] tangentSpaceNS productSpaceNS

private abbrev sliceProjectionGerm (a : Sphere)
    (F : ((EnergyTangentProduct a.val × Pol) × Mod) → FC) (k : Mod) :=
  RegularProjectionGerm F ((0,0) : EnergyTangentProduct a.val × Pol) k

private abbrev sliceLargeChart (a : Sphere) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (r : (EnergyTangentProduct a.val × Pol) → Y)
    (O : Set (EnergyTangentProduct a.val × Pol)) :=
  ResidualCoordinates r (0,0) O

private abbrev sliceSmallChart (a : Sphere) {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (r : (EnergyTangentProduct a.val × Pol) → Y)
    (O : Set (EnergyTangentProduct a.val × Pol)) :=
  ResidualCoordinates (fun t : EnergyTangentProduct a.val => r (t,0)) 0
    ((fun t => (t,0)) ⁻¹' O)

private abbrev sliceMarkSmooth (a : Sphere)
    (g : (EnergyTangentProduct a.val × Pol) → Mod)
    (U : Set (EnergyTangentProduct a.val × Pol)) : Prop :=
  ContDiffOn ℝ ∞ g U

set_option backward.isDefEq.respectTransparency true in
set_option genSizeOf false in
set_option genInjectivity false in
/-- Both charts use the single common residual of the full sphere
equation. All discriminant marks throughout the large chart are read
by its one continuous projective-graph section. -/
structure EnergySliceProductCharts where
  mark : Mk
  center_hit : atMark (centerEnergy).val 0 mark
  basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)
  idx : ProjectorChartIndex n (n-1) (Nrm x)
  k : Mod
  fr : Fr
  germ : sliceProjectionGerm (f := f) (x := x) (R := R) (J := J) centerEnergy (Eqs basis idx.pivot fr) k
  O : Set Par
  big : sliceLargeChart (f := f) (x := x) (R := R) (J := J) centerEnergy germ.residual O
  small : sliceSmallChart (f := f) (x := x) (R := R) (J := J) centerEnergy germ.residual O
  dimension : Module.finrank ℝ germ.read.toLinearMap.ker=cDim
  source_good : ∀ p∈small.chart.source,p∈zeroG ↔ (small.chart p).2≠0
  target_good : ∀ p∈big.chart.source,p∈largeG ↔ (big.chart p).2≠0
  record : chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot k=mark
  mark_smooth : sliceMarkSmooth (f := f) (x := x) (R := R) centerEnergy germ.mark O
  reads : ∀ p∈O,∀ otherMark : Mk,atMark (energyHemisphereFamily R (centerEnergy).val p.1) p.2 otherMark →
    otherMark=chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot (germ.mark p)
  frame : Module.Basis (Fin (2*n-1)) ℝ (K mark.val.1)
  frame_read : ∀ i,(frame i : Old x)=atRow fr k.1 i

local notation "Charts" => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q

include hR hf hs frames hn inj in
theorem exists_energy_slice_product_charts : Nonempty Charts := by
  classical
  let aux : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  have rank := (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R centerEnergy 0 q.val.property).1
  have miss : ∃ α : Angles,¬Surjective (compression (centerEnergy).val 0 α) := by
    by_contra! h
    exact q.property ⟨rank,h⟩
  obtain ⟨m₀,hit⟩ := (fullEnergy_failure_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c aux (centerEnergy).val 0).mpr miss
  obtain ⟨basis,idx,k,fr,«G»,O,B,A,_,frameData,_,_,smooth,_,dim,rec,sections,_,bigOk,smallOk⟩ :=
    full_energy_discriminant_slice_with_frame (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R centerEnergy metric
      hn inj η frames hR hf hs 0 q.val.property m₀ hit
  have record : chartMark (SparseIntegerCharacters.oldRows z) basis idx.pivot k=m₀ := by simpa only [«G».mark_at] using rec
  obtain ⟨U,_,loc,_,ker,_⟩ := frameData
  obtain ⟨ind,span⟩ := ker _ loc
  obtain ⟨W,read⟩ := physical_basis_at_record (M := M) (n := n) (f := f) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ θ d ds b ε δ C s hf hs fr basis idx.pivot
    k m₀ record ind span
  refine ⟨⟨m₀,hit,basis,idx,k,fr,«G»,O,B,A,dim,?_,?_,record,smooth,?_,W,read⟩⟩
  · intro p hp
    change (∀ α : Angles, Surjective (compression (energyHemisphereFamily R (centerEnergy).val p) (0 : Pol) α)) ↔
      ¬ (A.chart p).2 = 0
    simpa only [not_exists,not_not] using not_congr (smallOk p hp)
  · intro p hp
    change (∀ α : Angles, Surjective (compression (energyHemisphereFamily R (centerEnergy).val p.1) p.2 α)) ↔
      ¬ (B.chart p).2 = 0
    simpa only [not_exists,not_not] using not_congr (bigOk p hp)
  · exact fun p hp otherMark h => (sections p hp).2 otherMark h

namespace EnergySliceProductCharts
set_option maxHeartbeats 2000000

variable (H : EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q)
local notation "J₀" => H.big
local notation "A₀'" => H.small

def inclusionGerm : CostalkMapGerms.Germ zeroG largeG 0 (0,0) :=
  { f := fun p : Tg => (p,(0 : Pol))
    domain := univ
    near := univ_mem
    continuousOn := (continuous_id.prodMk continuous_const).continuousOn
    center := rfl
    preserves := fun _ _ h => h }

local notation "f₀" => inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R q

def parameterCoefficient : Orientation H.mark ≃+ IncidenceOrientation.OrientationLattice (Fin cDim) H.germ.read.toLinearMap.ker :=
  energyNormalCoefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R centerEnergy H.basis H.idx.pivot H.fr (0 : Pol)
    H.k H.germ H.mark H.record H.frame H.dimension

local notation "coefficient" => parameterCoefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H

def sourceCoefficient : Orientation H.mark ≃+ costalk zeroG (0:Tg) cDim :=
  (coefficient).trans (orientationIso A₀' zeroG H.source_good cDim (positiveSliceDegree n) H.dimension).symm

def targetCoefficient : Orientation H.mark ≃+ costalk largeG ((0,0):Par) cDim :=
  (coefficient).trans (orientationIso J₀ largeG H.target_good cDim (positiveSliceDegree n) H.dimension).symm

local notation "cs" => sourceCoefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H
local notation "ct" => targetCoefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H

private theorem push_common {U V L : Type*} [Add U] [Add V] [Add L]
    (a : U ≃+ L) (b' : V ≃+ L) (g : U → V) (compatible : ∀ u, b' (g u) = a u)
    (t : L) : g (a.symm t) = b'.symm t :=
  b'.injective ((compatible _).trans ((a.apply_symm_apply t).trans (b'.apply_symm_apply t).symm))

theorem pushed (w : Orientation H.mark) : (f₀).push cDim (cs w)=ct w := by
  let smallOrientation := orientationIso A₀' zeroG H.source_good cDim (positiveSliceDegree n) H.dimension
  let bigOrientation := orientationIso J₀ largeG H.target_good cDim (positiveSliceDegree n) H.dimension
  have sameResidual : H.germ.residual ∘ (f₀).f =ᶠ[𝓝 (0 : Tg)]
      (fun t : Tg => H.germ.residual (t,(0 : Pol))) :=
    Eventually.of_forall fun _ => rfl
  exact push_common smallOrientation bigOrientation (fun v => (f₀).push cDim v)
    (ResidualSliceCostalk.push_orientation H.small H.big H.source_good H.target_good f₀ sameResidual
      cDim (positiveSliceDegree n) H.dimension) (coefficient w)

variable (target : RadiusPair H.big)
  (N : Neighborhood (0 : EnergyTangentProduct q.val.val.val))
local notation "Ds" => TopCat.of {v : ↥((neighborhood A₀' (carrier A₀' J₀ f₀ target N)).val : Set Tg) // v.val ∉ zeroG}
local notation "Dt" => TopCat.of {v : ↥((neighborhood H.big target).val : Set Par) // v.val ∉ largeG}

def markOn : C(Dt,Mk) where
  toFun v := chartMark (SparseIntegerCharacters.oldRows z) H.basis H.idx.pivot (H.germ.mark v.val.val)
  continuous_toFun := by
    have point : Continuous (fun v : Dt => v.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have marked : Continuous (fun v : Dt => H.germ.mark v.val.val) :=
      H.mark_smooth.continuousOn.comp_continuous point (fun v => H.big.source_le v.val.property.1)
    exact (chartMark_continuous (SparseIntegerCharacters.oldRows z) H.basis H.idx.pivot).comp marked

local notation "ν" => markOn (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H target

theorem real_root (v : Dt) : atMark (energyHemisphereFamily R (centerEnergy).val v.val.val.1) v.val.val.2 (ν v) := by
  exact rootOfFailedRows (fun α : Angles => Surjective (compression
      (energyHemisphereFamily R (centerEnergy).val v.val.val.1) v.val.val.2 α))
    (atMark (energyHemisphereFamily R (centerEnergy).val v.val.val.1) v.val.val.2) (ν v) v.property
    (fullEnergy_failure_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
      H.basis (energyHemisphereFamily R (centerEnergy).val v.val.val.1) v.val.val.2)
    (H.reads v.val.val (H.big.source_le v.val.property.1))

local notation "ref" => (fun (v : Tg) (_ : v∈(neighborhood A₀' (carrier A₀' J₀ f₀ target N)).val) (h : v∉zeroG) => h)
local notation "arr" => locusArrow A₀' J₀ f₀ target N ref
local notation "μ" => ContinuousMap.comp ν (TopCat.Hom.hom arr)
local notation "S₀" => full
variable (j : ProjectiveMark (E := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (SparseIntegerCharacters.oldRows z))
local notation "weight" => (AddEquiv.symm (IntegralOrientationCover.Atlas.read S₀ j H.mark)) 1

include hf hs frames hn inj in
/-- The comparison lives on the actual pullback over the zero-polynomial
source roots. Its target uses independently defined signed chains on
the large rectangle. The two products use the independently read
common normal generator on their respective physical parameter spaces. -/
def signed_product_square :=
  chosenSliceComparison (B := Mk) (L := fun p : Mk => ↥(Orientation p))
    (grp := fun p : Mk => AddSubgroup.toAddCommGroup (Orientation p)) full j H.mark
    (P := Tg) (Q := Par) (E := H.germ.read.toLinearMap.ker) (F := H.germ.read.toLinearMap.ker)
    (U := zeroG) (V := largeG) H.small H.big H.source_good H.target_good f₀ target N
    ref ν cDim (positiveSliceDegree n) H.dimension H.dimension (fun w => cs w) (fun w => ct w)
    (pushed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q H)

end EnergySliceProductCharts

#print axioms energySliceDiscriminant
#print axioms EnergySliceProductCharts
#print axioms exists_energy_slice_product_charts
#print axioms EnergySliceProductCharts.inclusionGerm
#print axioms EnergySliceProductCharts.parameterCoefficient
#print axioms EnergySliceProductCharts.sourceCoefficient
#print axioms EnergySliceProductCharts.targetCoefficient
#print axioms EnergySliceProductCharts.pushed
#print axioms EnergySliceProductCharts.markOn
#print axioms EnergySliceProductCharts.real_root
#print axioms EnergySliceProductCharts.signed_product_square
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

