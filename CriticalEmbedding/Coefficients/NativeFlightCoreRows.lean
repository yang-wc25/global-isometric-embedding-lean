import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder

/-!
# Physical flight voucher and band aperture

The room carries its own labels, actual selected template, mean row, and
source collar. It is chosen once, before the square partition and its
positive-density readout. This layer is independent of the large installed
map and of the first-quote and spatial-flight election theorems.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _


private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance chartFormDualNorm {d : ℕ} {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (_root_.CriticalEmbedding.Convergence.Smoothing.ChartForm (CriticalEmbedding.E d) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.toNormedAddCommGroup

abbrev FirstQuotedSharedTargetSpec {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {a : ℝ} {h : ℕ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor met (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R) (stage J : ℕ) (par : PhysicalFeedbackParameters n stage)
    (amp scalar : ℝ) (w : {s : ℝ // 0 < s}) (fee : ℕ → ℝ × ℝ) : Prop :=
  ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
  let G := E₀.gaussian R order
  (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
    WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (target k).chartRead i z) (fee k).1 ∧
    ∀ a : Fin (R i.val).packet.count, WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k •
      (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
  ∀ p ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
    ∀ d ∈ Icc (0 : ℝ) (Real.sqrt (amp ^ x)), ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain),
    (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), d ^ k.val * (target k.val).intensities R E₀ k.val scalar i z
      ((G i).labels z a).1 ((G i).labels z a).2

abbrev SpatialFlightZeroDensitySpec {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {a : ℝ} {h : ℕ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor met (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R) (stage J : ℕ) (scalar unitVal amp : ℝ) (hamp : 0 < amp) : Prop :=
  ∀ (order : ℕ) (i : ↥E₀.labels), let N := E₀.equation R i; let A := E₀.cover R i; let G := E₀.gaussian R order i
    let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (amp ^ blockExponent stage),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos hamp _)⟩
    ForcingJet J v N.domain (N.domain ∩ site.obs (own i.val))
      (N.materialMeanDifference A (E₀.table R order i) site.demand scalar 0) unitVal ∧
    ∀ (a : Fin (R i.val).packet.count) (z : N.domain),
      0 < (E₀.sharedTargets R order scalar 0).intensities R E₀ 0 scalar i z
        (G.labels z a).1 (G.labels z a).2

abbrev SpatialFlightStageTargetSpec {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {a : ℝ} {h : ℕ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor met (laws (own xm)) (bodies (own xm)) a xm)
    (E₀ : ReachedGaussianPartition R) (stage J : ℕ) (par : PhysicalFeedbackParameters n stage)
    (amp scalar : ℝ) (w : {s : ℝ // 0 < s}) (fee : ℕ → ℝ × ℝ) (gradeCond : Prop) : Prop :=
  ∀ order : ℕ, let targets := E₀.sharedTargets R order scalar
  let G := E₀.gaussian R order
  (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
    WeightedJetBound (J - k) w O (fun z => (w : ℝ) ^ k • (targets k).chartRead i z) (fee k).1 ∧
    ∀ a : Fin (R i.val).packet.count, WeightedJetBound (J - k) w O
      (fun z => (w : ℝ) ^ k • (targets k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
  (gradeCond →
    ∀ p ≤ J, ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
    ∀ d ∈ Icc (0 : ℝ) (Real.sqrt (amp ^ x)), ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : (E₀.equation R i).domain),
    (1 / 2 : ℝ) ≤ ∑ k : Fin (p + 1), d ^ k.val * (targets k.val).intensities R E₀ k.val scalar i z
      ((G i).labels z a).1 ((G i).labels z a).2)


/-- The native finite menu already supplies the correct cardinality.
No reduction of the installed template-label type is required. -/
theorem flight_slot_card {I : Type*} [Fintype I] {m : ℕ} (index : Fin m ≃ I) :
    Fintype.card I = m :=
  (Fintype.card_congr index.symm).trans (Fintype.card_fin m)

/-- The paid angle threshold controls *both* band radii (indeed every larger
band exponent), without reselecting the physical source. -/
theorem paid_flight_radius {amplitude coarse x β loss flight : ℝ}
    (hp : 0 < amplitude) (hOne : amplitude ≤ 1) (hx : coarse ≤ x)
    (cash : amplitude ^ loss * 32 ≤ flight) :
    8 * amplitude ^ (x / 2 - β) ≤
      (1 + flight) * amplitude ^ (coarse / 2 - β - loss) / 4 := by
  have smaller := Real.rpow_le_rpow_of_exponent_ge hp hOne
    (show coarse / 2 - β ≤ x / 2 - β by linarith only [hx])
  have prod : amplitude ^ (coarse / 2 - β - loss) * amplitude ^ loss =
      amplitude ^ (coarse / 2 - β) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have scaled := mul_le_mul_of_nonneg_left cash
    (Real.rpow_nonneg hp.le (coarse / 2 - β - loss))
  rw [← mul_assoc, prod] at scaled
  nlinarith only [scaled, smaller, Real.rpow_nonneg hp.le (coarse / 2 - β - loss)]

/-- The true first-quote radius uses its surplus of one in the coefficient
33, even if no loss is needed. -/
theorem quoted_flight_radius {amplitude coarse x β loss : ℝ}
    (hp : 0 < amplitude) (hOne : amplitude ≤ 1) (hx : coarse ≤ x) (hloss : 0 ≤ loss) :
    8 * amplitude ^ (x / 2 - β) ≤
      (1 + 32 : ℝ) * amplitude ^ (coarse / 2 - β - loss) / 4 := by
  have smaller := Real.rpow_le_rpow_of_exponent_ge hp hOne
    (show coarse / 2 - β - loss ≤ x / 2 - β by linarith only [hx, hloss])
  linarith only [smaller, Real.rpow_nonneg hp.le (coarse / 2 - β - loss)]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- This is the already purchased physical room, with its actual native
menu and entire coefficient ledger. The aperture and every cost refer to
the same room and the same finite set of labels. -/
structure NativeFirstFlightRoomVoucher (x : M) (t : ℝ) (J : ℕ) (w : {s : ℝ // 0 < s})
    (count : ℕ) (rate value mass joint bound γ slow scalar : ℝ)
    (nativeWidth : {s : ℝ // 0 < s}) (unit : ℝ) where
  room : OriginalSpatialSiteRoom (h := h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x
  radius_eq : room.radius = t / 4
  collar : Metric.closedBall room.center (2 * room.radius) ⊆ CenteredGaussianMenu.sourceInterior site (owner x)
  cut : room.ground.cut = physicalGroundCutoff n
  observed : room.active ⊆ site.obs (owner x)
  size : ℕ
  slots : Fin size ≃ Fin room.packet.count
  card_le : size ≤ count
  normed : ∀ z ∈ room.active, ‖room.packet.templateRaw slots z‖ ≤ bound
  margin : ∀ z ∈ room.active, ∀ a : Fin size, ∀ u : Model, ‖u‖ = 1 →
    let p := room.packet.templateRaw slots z a
    ∃ j, γ / 2 ≤ inner ℝ (p.2.1 (p.1 j)) u
  rawPrice : WeightedJetBound J w room.active (room.packet.templateRaw slots) slow
  damping : room.packet.PolynomialGaussianBounds r rate value
  jointPaid : ∀ Z ⊆ room.packet.window, room.packet.JointCoefficientPrice J w Z joint
  massBounds : (compactMaterialHaar room.packet.commonBody room.packet.commonHaar).real univ ≤ mass ∧
    ∀ j, (room.packet.density j : ℝ) ≤ mass
  mean : room.packet.PhysicalMeanPrice slots site (owner x) J nativeWidth scalar unit true

/-- No Taylor calculation is unfolded in deriving the four physical
admissions from a real radius receipt on the same partition. -/
theorem ReachedGaussianPartition.admitsBand_of_flight_radius (order : ℕ) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) {x amp : ℝ} (hx : 0 ≤ x)
    (hp : 0 < amp) (hOne : amp ≤ 1)
    (kept : E₀.width = (fun y => (R y).radius / 2))
    (collars : ∀ i : ↥E₀.labels, closedBall (R i.val).center (2 * (R i.val).radius)
      ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val))
    (radius : ∀ i : ↥E₀.labels, 8 * amp ^ (x / 2 - P.β) ≤ (R i.val).radius) :
    Real.sqrt (amp ^ x) ≤ 1 ∧ ∀ i a, E₀.admitsBand R order P x amp i a := by
  have small : Real.sqrt (amp ^ x) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    exact Real.rpow_le_one hp.le hOne (by positivity)
  have roots : Real.sqrt (amp ^ x) ≤ amp ^ (x / 2 - P.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hOne (by linarith only [P.beta_pos])
  refine ⟨small, ?_⟩
  intro i a
  obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order kept collars i a
  have capOk : amp ^ (x / 2 - P.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [capEq]
    linarith only [radius i]
  have offset := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg hp.le (x / 2 - P.β))
  refine ⟨small, roots.trans capOk, capOk, ?_⟩
  rw [congrFun kept i.val]
  nlinarith only [offset, radius i]


/-- All consumed inputs come from the one family of room vouchers, not a
second election after the finite partition or Taylor order is chosen.
The expensive installed-map telescope is absent from this theorem. -/
theorem NativeFirstFlightRoomVoucher.shared_targets
    {stage J count : ℕ} {t : ℝ} {w nativeWidth : {s : ℝ // 0 < s}}
    {rate value mass joint bound γ slow scalar unit : ℝ}
    (rows : ∀ x : M, NativeFirstFlightRoomVoucher (site := site) (owner := owner)
      (tensor := tensor) (metric := metric) (law := law) (body := body) (r := r) (h := h)
      x t J w count rate value mass joint bound γ slow scalar nativeWidth unit) :
    let roomsAt := fun x : M => (rows x).room
    ∀ (E₀ : ReachedGaussianPartition roomsAt) (P : PhysicalFeedbackParameters n stage)
      (flight : ℝ), 0 ≤ flight →
      E₀.PhysicalBumps roomsAt w → (w : ℝ) ≤ 1 → (site.scale : ℝ) ≤ 1 →
      ∀ amplitude : ℝ, 0 < amplitude →
      (1 + flight) * amplitude ^ (blockExponent stage / 2 - P.β - P.η) / 128 ≤ (w : ℝ) →
      ∀ (ratePos : 0 < rate), 1 ≤ mass → ∀ (marginPos : 0 < γ), 1 ≤ slow →
      let tensorPrice := physicalDemandJetFee site.atlas stage J
      let fee := physicalSolvedSourcePrices site.atlas ⟨site.window, site.closed, site.inside⟩ tensor
        J count (‖integerFeedbackStressRead tensor‖ * tensorPrice) mass joint rate value bound
        (γ / 2) slow scalar ratePos (half_pos marginPos)
      (∀ o, ForcingJet J w (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
      amplitude ≤ physicalSharedDensityEntry P flight site.atlas.radius fee J →
      FirstQuotedSharedTargetSpec roomsAt E₀ stage J P amplitude scalar w fee := by
  intro roomsAt E₀ P flight hf bumps one siteSmall amplitude hp length ratePos massOne marginPos slowOne tensorPrice fee source entry
  intro order
  exact E₀.shared_density_on_larger_scale roomsAt order stage J P flight hf w bumps one siteSmall
    amplitude hp length count rate value mass joint bound γ slow scalar ratePos massOne marginPos slowOne
    (fun i => (rows i.val).size) (fun i => (rows i.val).slots)
    (fun i => (rows i.val).card_le) (fun i => (rows i.val).cut) (fun i => (rows i.val).damping)
    (fun i => (rows i.val).massBounds.1) (fun i => (rows i.val).massBounds.2)
    nativeWidth unit (fun i => (rows i.val).mean) (fun i => (rows i.val).observed)
    (fun i => (rows i.val).normed) (fun i => (rows i.val).margin)
    (fun i => (rows i.val).rawPrice) (fun i => (rows i.val).jointPaid) source entry

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
