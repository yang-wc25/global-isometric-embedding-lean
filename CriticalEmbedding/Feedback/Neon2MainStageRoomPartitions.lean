import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2RadialTraceShrink
import CriticalEmbedding.Feedback.Neon2TwoPartitionTemplateData
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder

/-! The two partitions and their actual-window admissibility, separated
from the coefficient/declared-budget-heavy stage closure. -/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageClosure

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section RoomPartitions

universe uM uL

/-- The exact source-window payment implies admission for the unchanged
partition and material slot; no new Gaussian draw or price is used. -/
private theorem room_band_of_actual_window
    {n h : ℕ} {M L : Type*} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor metric
      (laws (own xm)) (bodies (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (kept : E₀.width = (fun xm => (R xm).radius / 2)) {t : ℝ}
    (hWinBall : ∀ xm : M, (R xm).packet.window = Metric.ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (own xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hInside : ∀ xm : M, 2 * (R xm).radius < t)
    (order stage : ℕ) (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (paid : ∀ xm : M, 8 * site.amplitude ^ (x / 2 - par.β) ≤ (R xm).radius) :
    ∀ i a, E₀.admitsBand R order par x site.amplitude i a := by
  have collars (i : ↥E₀.labels) :
      Metric.closedBall (R i.val).center (2 * (R i.val).radius) ⊆
        CenteredGaussianMenu.sourceInterior site (own i.val) := by
    intro z hz
    have hzBall : z ∈ Metric.ball (R i.val).center t :=
      Metric.closedBall_subset_ball (hInside i.val) hz
    have roomInside : Metric.ball (R i.val).center t ⊆
        (site.chart (own i.val)).target ∩ ((site.chart (own i.val)).symm ⁻¹' site.window (own i.val)) := by
      intro y hy
      have hyWin : y ∈ (R i.val).packet.window := by rw [hWinBall i.val]; exact hy
      exact ⟨(R i.val).normal.inside ((R i.val).packet.inDomain hyWin),
        hObsWin (own i.val) y (hWinObs i.val hyWin)⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzBall) roomInside)
  intro i a
  have hSpan : 0 < x / 2 - par.β := by
    have hb := par.growing_radius_exponent band
    linarith
  have hSmall : Real.sqrt (site.amplitude ^ x) ≤ site.amplitude ^ (x / 2 - par.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    linarith only [par.beta_pos]
  have hOne := hSmall.trans (Real.rpow_le_one site.positive.le site.small hSpan.le)
  have hGeom := E₀.band_geometry_on_original_balls R order kept collars i a
  have hTube := hGeom.1
  have hCut := hGeom.2.1
  have hPay := paid i.val
  have hNative : site.amplitude ^ (x / 2 - par.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [hTube]
    linarith only [hPay]
  have hOffset := mul_le_mul_of_nonneg_left hCut (Real.rpow_nonneg site.positive.le (x / 2 - par.β))
  refine ⟨hOne, hSmall.trans hNative, hNative, ?_⟩
  rw [congrFun kept i.val]
  nlinarith only [hOffset, hPay]

private theorem stage_twoBand_room_partitions_core
    {n h stage : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {radR : ℝ}
    (par : PhysicalFeedbackParameters n stage)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor metric
      (laws (own xm)) (bodies (own xm)) radR xm)
    (w₀ d₀ step₀ step₁ : Pos) {t : ℝ}
    (hw₀Def : (w₀ : ℝ) = t / 128)
    (hd₀Def : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hRadR : ∀ xm : M, (R xm).radius = t / 4)
    (h256 : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (hWinBall : ∀ xm : M, (R xm).packet.window = ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (own xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hw₀1 : (w₀ : ℝ) ≤ 1) (hd₀1 : (d₀ : ℝ) ≤ 1) (hd₀LeW₀ : (d₀ : ℝ) ≤ (w₀ : ℝ))
    (hAdm0Price : 8 * site.amplitude ^ (blockExponent stage / 2 - par.β) ≤ t / 4) :
    let R_shrunk : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (own xm) tensor metric
      (laws (own xm)) (bodies (own xm)) radR xm :=
      fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [h256 xm, d₀.property])
    ∃ (E₀ : ReachedGaussianPartition R) (E₁ : ReachedGaussianPartition R_shrunk),
      E₀.width = (fun x => (R x).radius / 2) ∧
      E₀.PhysicalBumps R w₀ ∧
      (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R i.val).center < 2 * (w₀ : ℝ)) ∧
      E₁.width = (fun x => (R_shrunk x).radius / 2) ∧
      E₁.PhysicalBumps R_shrunk d₀ ∧
      (∀ p : M, ∃ i : ↥E₁.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R_shrunk i.val).center < 2 * (d₀ : ℝ)) ∧
      (∀ j : ↥E₁.labels,
        closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window ∧
        (site.chart (own j.val)).symm '' closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own j.val)) ∧
      (∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ball (R_shrunk j.val).center (8 * (d₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ i : ↥E₀.labels, ∀ m ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step₀,
        closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ∀ m ∈ physicalLatticeSites (closedBall (R_shrunk j.val).center (E₁.width j.val))
        (isCompact_closedBall _ _) step₁,
        closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count),
        E₀.admitsBand R 0 par (blockExponent stage) site.amplitude i a) ∧
      (∀ (j : ↥E₁.labels) (a : Fin (R_shrunk j.val).packet.count),
        E₁.admitsBand R_shrunk 0 par (blockExponent stage + 2 * par.β) site.amplitude j a) := by
  intro R_shrunk
  have htPos : 0 < t := by have := w₀.property; linarith only [this, hw₀Def]
  have hE₀ :=
    exists_reached_gaussian_partition_with_small_cover R (w₀ : ℝ) w₀.property hw₀1
      (fun xm => by rw [hRadR xm, hw₀Def]; ring)
  let E₀ := hE₀.choose
  have hW₀ := hE₀.choose_spec.1
  have hB₀ := hE₀.choose_spec.2.1
  have hCov₀ := hE₀.choose_spec.2.2
  have hE₁ :=
    exists_reached_gaussian_partition_with_small_cover R_shrunk (d₀ : ℝ) d₀.property hd₀1
      (fun xm => rfl)
  let E₁ := hE₁.choose
  have hW₁ := hE₁.choose_spec.1
  have hB₁ := hE₁.choose_spec.2.1
  have hCov₁ := hE₁.choose_spec.2.2
  have hCoarseWin₁ (j : ↥E₁.labels) :
      closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window ∧
      (site.chart (own j.val)).symm '' closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own j.val) := by
    have hSub : closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window := by
      change closedBall (R j.val).center (8 * (w₀ : ℝ)) ⊆ (R j.val).packet.window
      rw [hWinBall j.val]
      exact closedBall_subset_ball (by linarith only [hw₀Def, htPos])
    refine ⟨hSub, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hObsWin (own j.val) z (hWinObs j.val (hSub hz))
  have hBall8Win₀ (i : ↥E₀.labels) : ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ (R i.val).packet.window := by
    rw [hWinBall i.val]
    exact ball_subset_ball (by linarith only [hw₀Def, htPos])
  have hBall8Win₁ (j : ↥E₁.labels) : ball (R_shrunk j.val).center (8 * (d₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window := by
    change ball (R j.val).center (8 * (d₀ : ℝ)) ⊆ (R j.val).packet.window
    rw [hWinBall j.val]
    exact ball_subset_ball (by linarith only [hd₀LeW₀, hw₀Def, htPos])
  have hLatWin₀ (i : ↥E₀.labels) (m : Fin n → ℤ)
      (hm : m ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step₀) :
      closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R i.val).packet.window := by
    have hCtr : physicalLatticeSite (step₀ : ℝ) m ∈ closedBall (R i.val).center (E₀.width i.val) :=
      (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ m).mp hm
    have hDist := mem_closedBall.mp hCtr
    rw [congrFun hW₀ i.val, hRadR i.val] at hDist
    intro y hy
    rw [hWinBall i.val, mem_ball]
    have hyM := mem_closedBall.mp hy
    have hTri := dist_triangle y (physicalLatticeSite (step₀ : ℝ) m) (R i.val).center
    linarith only [hTri, hyM, hDist, hw₀Def, htPos]
  have hLatWin₁ (j : ↥E₁.labels) (m : Fin n → ℤ)
      (hm : m ∈ physicalLatticeSites (closedBall (R_shrunk j.val).center (E₁.width j.val)) (isCompact_closedBall _ _) step₁) :
      closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R_shrunk j.val).packet.window := by
    have hCtr : physicalLatticeSite (step₁ : ℝ) m ∈ closedBall (R_shrunk j.val).center (E₁.width j.val) :=
      (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ m).mp hm
    have hDist := mem_closedBall.mp hCtr
    have hW1Eq : E₁.width j.val = 16 * (d₀ : ℝ) := by
      rw [congrFun hW₁ j.val]; change (32 * (d₀ : ℝ)) / 2 = 16 * (d₀ : ℝ); ring
    rw [hW1Eq] at hDist
    change dist (physicalLatticeSite (step₁ : ℝ) m) (R j.val).center ≤ 16 * (d₀ : ℝ) at hDist
    intro y hy
    change y ∈ (R j.val).packet.window
    rw [hWinBall j.val, mem_ball]
    have hyM := mem_closedBall.mp hy
    have hTri := dist_triangle y (physicalLatticeSite (step₁ : ℝ) m) (R j.val).center
    linarith only [hTri, hyM, hDist, hd₀LeW₀, hw₀Def, htPos]
  have hAdm₀ := room_band_of_actual_window R E₀ hW₀ hWinBall hWinObs hObsWin
    (fun xm => by rw [hRadR xm]; linarith only [htPos]) 0 stage par (Or.inl rfl)
    (fun xm => by rw [hRadR xm]; exact hAdm0Price)
  have hAdm₁ := room_band_of_actual_window R_shrunk E₁ hW₁ hWinBall hWinObs hObsWin
    (fun xm => by change 2 * (32 * (d₀ : ℝ)) < t; linarith only [h256 xm, hRadR xm, d₀.property])
    0 stage par (Or.inr rfl)
    (fun xm => by
      change 8 * site.amplitude ^ ((blockExponent stage + 2 * par.β) / 2 - par.β) ≤ 32 * (d₀ : ℝ)
      have hExpEq : (blockExponent stage + 2 * par.β) / 2 - par.β = blockExponent stage / 2 := by ring
      have hPowEq : site.amplitude ^ (blockExponent stage / 2) = (d₀ : ℝ) := by
        rw [hd₀Def, Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]; congr 1; ring
      rw [hExpEq, hPowEq]
      linarith only [d₀.property])
  exact ⟨E₀, E₁, hW₀, hB₀, hCov₀, hW₁, hB₁, hCov₁, hCoarseWin₁,
    hBall8Win₀, hBall8Win₁, hLatWin₀, hLatWin₁, hAdm₀, hAdm₁⟩

/-- From ONE reached room family `R` (radius `t / 4`, `256 * d₀ < t / 4`, window `ball center t ⊆ site.obs`)
and `trace₀`, shrinks to `R_shrunk` (radius `32 * d₀`) preserving `OriginalRadialRoomTrace`, constructs
BOTH small-cover partitions `(E₀, E₁)` via `exists_reached_gaussian_partition_with_small_cover`, and
discharges all coarse-window, ball-8, lattice-window, and `admitsBand` obligations! -/
theorem stage_twoBand_room_partitions
    {n stage : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos (fun _ => 0)} {mM : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε : ℝ}
    {Cm : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : Reference.Draft.Metric n M}
    {Bf : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) Bf}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {atlas : BufferedScalarAtlas L n M} {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ eb : Module.Basis (Fin n) ℝ (E n)} {chart : L → M} {r δ₁ : ℝ}
    {δpos : 0 < δ₁} {cbk : OriginalTerminalTemplates (names := inventoryMeasuredRowNames inv)
      (atlas := atlas) (g := g) (spray := spray) (q := parameter) (fields := fields)
      j₀ basis₀ chart (registeredStressCoordinateMetric n) eb
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k => nativeSamplingUnitBall k) r}
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    (par : PhysicalFeedbackParameters n stage)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody atlas chart (own xm)))
      site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm)
    (trace₀ : ∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R xm) true)
    (w₀ d₀ step₀ step₁ : Pos) {t : ℝ}
    (hw₀Def : (w₀ : ℝ) = t / 128)
    (hd₀Def : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hRadR : ∀ xm : M, (R xm).radius = t / 4)
    (h256 : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (hWinBall : ∀ xm : M, (R xm).packet.window = ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (own xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hw₀1 : (w₀ : ℝ) ≤ 1) (hd₀1 : (d₀ : ℝ) ≤ 1) (hd₀LeW₀ : (d₀ : ℝ) ≤ (w₀ : ℝ))
    (hAdm0Price : 8 * site.amplitude ^ (blockExponent stage / 2 - par.β) ≤ t / 4)
    (hStepFit₀ : Real.sqrt (n : ℝ) * (step₀ : ℝ) ≤ 16 * (w₀ : ℝ))
    (hStepFit₁ : Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ 16 * (d₀ : ℝ)) :
    let R_shrunk : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (Hh := nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
        (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart (own xm)) j₀ g
        (originalCutoffBody atlas chart (own xm)))
      site (own xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm :=
      fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [h256 xm, d₀.property])
    (∀ xm : M, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_shrunk xm) true) ∧
    ∃ (E₀ : ReachedGaussianPartition
          (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
            (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
            (originalCutoffBody atlas chart o))
          (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) R)
      (E₁ : ReachedGaussianPartition
          (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
            (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
            (originalCutoffBody atlas chart o))
          (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) R_shrunk),
      E₀.width = (fun x => (R x).radius / 2) ∧
      ReachedGaussianPartition.PhysicalBumps
        (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
          (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
          (originalCutoffBody atlas chart o))
        (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
        R E₀ w₀ ∧
      (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R i.val).center < 2 * (w₀ : ℝ)) ∧
      E₁.width = (fun x => (R_shrunk x).radius / 2) ∧
      ReachedGaussianPartition.PhysicalBumps
        (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
          (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
          (originalCutoffBody atlas chart o))
        (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
        R_shrunk E₁ d₀ ∧
      (∀ p : M, ∃ i : ↥E₁.labels, p ∈ (site.chart (own i.val)).source ∧
        dist (site.chart (own i.val) p) (R_shrunk i.val).center < 2 * (d₀ : ℝ)) ∧
      (∀ j : ↥E₁.labels,
        closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window ∧
        (site.chart (own j.val)).symm '' closedBall (R_shrunk j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own j.val)) ∧
      (∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w₀ : ℝ)) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ball (R_shrunk j.val).center (8 * (d₀ : ℝ)) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ i : ↥E₀.labels, ∀ m ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step₀,
        closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R i.val).packet.window) ∧
      (∀ j : ↥E₁.labels, ∀ m ∈ physicalLatticeSites (closedBall (R_shrunk j.val).center (E₁.width j.val))
        (isCompact_closedBall _ _) step₁,
        closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R_shrunk j.val).packet.window) ∧
      (∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count),
        ReachedGaussianPartition.admitsBand (n := n) (L := L) (S := StressCoordinateModel n)
          (h := criticalDim n - n)
          (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
            (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
            (originalCutoffBody atlas chart o))
          (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
          R E₀ 0 par (blockExponent stage) site.amplitude i a) ∧
      (∀ (j : ↥E₁.labels) (a : Fin (R_shrunk j.val).packet.count),
        ReachedGaussianPartition.admitsBand (n := n) (L := L) (S := StressCoordinateModel n)
          (h := criticalDim n - n)
          (H := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
            (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
            (originalCutoffBody atlas chart o))
          (law := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
          R_shrunk E₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude j a) := by
  intro R_shrunk
  refine ⟨fun xm => originalRadialRoomTrace_shrinkRadius (trace₀ xm) (32 * (d₀ : ℝ))
    (mul_pos (by norm_num) d₀.property) (by linarith only [h256 xm, d₀.property]), ?_⟩
  exact stage_twoBand_room_partitions_core
    (Hh := fun o => nominalUnitChartCore basis₀ inv raw z mM ρ sf θ d ds ε (1 : ℝ) Cm code weight
      (fun _ _ => 1) Bf parameter (fun h x => (fields.2.1 h x).2) (chart o) j₀ g
      (originalCutoffBody atlas chart o))
    (laws := fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
    (bodies := fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
    par R w₀ d₀ step₀ step₁ hw₀Def hd₀Def hRadR h256 hWinBall hWinObs hObsWin
    hw₀1 hd₀1 hd₀LeW₀ hAdm0Price

end RoomPartitions

end CriticalEmbedding.Feedback.Neon2MainStageClosure
