import CriticalEmbedding.Feedback.Neon2HighOrderFirstArray
import CriticalEmbedding.Feedback.Neon2HighOrderInitialArray
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
import CriticalEmbedding.Feedback.Neon2CoarseFourthJet

/-!
# Arbitrary-Order Room Geometry, First-Array Row/Frame Jets, and Template/Gaussian Jets

Supplies all room-level analytic and geometric bridges needed by the upgraded unconditional
Two-Band root entrance (`Neon2TwoBandRootEntrance`) to feed `Neon2CoarseHighOrderFourthBridge`
and `Neon2TwoPartitionJointLLL` at ANY post-`par`, pre-state derivative order `J₂ : ℕ` without
requiring `chartComparisonDemand` beyond `quarticFeedbackOrder`:

1. **Section 1 — Band-1 Coarse Room Geometry & Joint-LLL Continuity**:
   - `exists_wide_band1_cap`: proves `256 * √(h ^ blockExponent stage) < 33 * h ^ (e/2 - e/640) / 4`.
   - `exists_coarse_band1_partition`: constructs the Band-1 coarse partition `E₀c` at radius `32 * d₀`
     with `PhysicalBumps _ d₀` and `(E₀c.equation _ i).domain ⊆ site.obs (own i.val)`.
   - `admitsBand_coarse_band1`: unconditionally proves `E₀₂.admitsBand R₂ order par site.exponent h i a`
     on the coarse Band-1 partition (zero extra `h`-cap needed since `8 * d₀ ≤ 32 * d₀`!).
   - `continuousOn_nominalPacketShape_on_unitChartCore`: proves the exact `ContinuousOn` hypothesis
     (`smoothShape`) consumed by `Neon2TwoPartitionJointLLL.exists_twoPartition_charged_mixed_grid_packets`.

2. **Section 2 — First-Array-Only Arbitrary-Order Row & Frame Jet Bounds**:
   - `FirstArrayOrderAt`: bundles `PhysicalAnalyticState` with `w ^ (j - 1) * ‖D^j (physicalComparisonFirstArray ...)‖ ≤ 1`
     up to ANY `N : ℕ` (strictly independent of `chartComparisonDemand`!).
   - `FirstArrayOrderAt.shape_budget`: drop-in replacement for `normalized_native_shape_budget_at_source_order`.
   - `stage0_firstArrayOrderAt_of_positiveRows` & `later_firstArrayOrderAt_of_cap`: unconditionally
     construct `FirstArrayOrderAt` at BOTH `stage = 0` (via `OriginalInstalledPositiveRows` +
     `exists_physicalComparisonFirstArray_perturbation_cap`) and `stage ≥ 1` (via
     `exists_physicalComparisonFirstArray_cap`).
   - `stage0_highOrder_affine_row_frame_on_band` & `later_highOrder_affine_row_frame_on_band`:
     deliver `WeightedJetBound J₂ ⟨2 * t, _⟩ (closedBall y (2 * t))` for `N.row`, `fderiv ℝ N.row`,
     and `N.frame` at ANY order `J₂ ≥ 1` with zero circularity at `stage = 0` (`maxμ` after `H`)
     and pure post-`Fout` amplitude caps at `stage ≥ 1`.

3. **Section 3 — Arbitrary-Order `J₂` Room Template & Gaussian Coefficient Jets**:
   - `twoBandSlowFee` & `twoBandJointFee`: explicit pre-state formulas depending only on
     `(book, bank, tol, Kfast, η, r, J₂)` (100% independent of `xm, state, phase, wave`).
   - `highOrder_room_template_and_gaussian_jets`: combines `W.raw_spatial_price`,
     `menu.common_coefficient_price`, `same.joint_price`, `W.cost`, and `W.margin` to deliver
     `hRawNorm`, `hRawMargin`, `hRawJet (J₂, d₀)`, and `hGaussJet (J₂, d₀)` on all of `room.packet.window`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

universe u v

/-! ## Section 1: Band-1 Coarse Room Geometry & Joint-LLL Continuity -/

section Band1Geometry

/-- Pre-state amplitude cap ensuring `256 * √(h ^ blockExponent stage) < (1 + 32) * h ^ (e/2 - e/640) / 4`
so the Band-0 room radius `t / 4` strictly dominates `256 * d₀` (required by `originalSpatialSiteRoom_withDemand`). -/
theorem exists_wide_band1_cap (stage : ℕ) :
    ∃ cap > (0 : ℝ), cap ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      256 * Real.sqrt (h ^ blockExponent stage) <
        ((1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 4 := by
  have hePos : 0 < blockExponent stage / 640 := div_pos (blockExponent_pos stage) (by norm_num)
  obtain ⟨cap, hcapPos, hcapLe1, hAbs⟩ :=
    exists_rpow_absorb_cap hePos (show (0 : ℝ) < 1 / 128 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  refine ⟨cap, hcapPos, hcapLe1, ?_⟩
  intro h hh hle
  have h1 : 1 * h ^ (blockExponent stage / 640) ≤ 1 / 128 := hAbs h hh hle
  rw [one_mul] at h1
  have hSqrt : Real.sqrt (h ^ blockExponent stage) = h ^ (blockExponent stage / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hSplit : h ^ (blockExponent stage / 2) =
      h ^ (blockExponent stage / 2 - blockExponent stage / 640) * h ^ (blockExponent stage / 640) := by
    rw [← Real.rpow_add hh]
    congr 1; ring
  have hPosBase : 0 < h ^ (blockExponent stage / 2 - blockExponent stage / 640) :=
    Real.rpow_pos_of_pos hh _
  rw [hSqrt, hSplit]
  have hStep : 256 * (h ^ (blockExponent stage / 2 - blockExponent stage / 640) *
      h ^ (blockExponent stage / 640)) ≤
      2 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hPosBase.le
    linarith
  linarith

/-- Build the Band-1 coarse partition `E₀c` at radius `32 * d₀` (width `16 * d₀`), preserving
`PhysicalBumps _ d₀`, `E₀c.width = fun x => (R_shrunk x).radius / 2`, and `(E₀c.equation _ i).domain ⊆ site.obs (own i.val)`. -/
theorem exists_coarse_band1_partition {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met laws bodies a xm)
    (d₀ : {t : ℝ // 0 < t}) (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (hObs : ∀ xm : M, (R xm).active ⊆ site.obs (own xm)) :
    let R_shrunk := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (by positivity) (by linarith only [hwide xm, d₀.property])
    ∃ E₀c : ReachedGaussianPartition R_shrunk,
      E₀c.width = (fun x => (R_shrunk x).radius / 2) ∧
      E₀c.PhysicalBumps R_shrunk d₀ ∧
      ∀ i : ↥E₀c.labels, (E₀c.equation R_shrunk i).domain ⊆ site.obs (own i.val) := by
  intro R_shrunk
  obtain ⟨E₀c, hKept, hBumps⟩ :=
    exists_reached_gaussian_partition_on_flight (R := R_shrunk) (d₀ : ℝ) d₀.property hd₀One (fun _ => rfl)
  refine ⟨E₀c, hKept, hBumps, ?_⟩
  intro i z hz
  have hSub : Metric.ball (R i.val).center (32 * (d₀ : ℝ)) ⊆ Metric.ball (R i.val).center (R i.val).radius :=
    Metric.ball_subset_ball (by linarith only [hwide i.val, d₀.property])
  exact hObs i.val (hSub hz)

/-- **Unconditional Band-1 Admission (`hAdmits₂`) on the Coarse Partition `E₀₂`**:
Needs ZERO extra `h`-cap beyond `site.amplitude ≤ 1`, `d₀ ≤ 1`, and `hwide : 256 * d₀ < (R xm).radius`,
because on Band 1 (`x = e + 2β`), `h^(x/2 - β) = d₀` and `(R₂ i).radius = 32 * d₀ ≥ 8 * d₀` (4× margin!). -/
theorem admitsBand_coarse_band1 {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met laws bodies a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hSmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (by positivity) (by linarith only [hwide xm, d₀.property])))
    (hKept : E₀c.width = (fun x => (originalSpatialSiteRoom_shrinkRadius (R x) (32 * (d₀ : ℝ))
      (by positivity) (by linarith only [hwide x, d₀.property])).radius / 2))
    (order : ℕ) :
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit (hSmooth (own xm)) d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand R T_unit hSmooth d₀ hwide E₀c
    ∀ i a, E₀₂.admitsBand R₂ order par site.exponent site.amplitude i a := by
  intro R₂ E₀₂ i idx
  have hKept₂ : E₀₂.width = (fun x => (R₂ x).radius / 2) := by
    funext x
    change E₀c.width x = (R₂ x).radius / 2
    rw [congrFun hKept x, originalSpatialSiteRoom_withDemand_radius]
    rfl
  have hCollars₂ : ∀ j : ↥E₀₂.labels,
      Metric.closedBall (R₂ j.val).center (2 * (R₂ j.val).radius) ⊆
        CenteredGaussianMenu.sourceInterior { site with demand := T_unit } (own j.val) := by
    intro j
    have hRad₂ : (R₂ j.val).radius = 32 * (d₀ : ℝ) :=
      originalSpatialSiteRoom_withDemand_radius (R j.val) T_unit (hSmooth (own j.val)) d₀ (hwide j.val)
    have hSub : Metric.closedBall (R j.val).center (2 * (32 * (d₀ : ℝ))) ⊆
        closure (Metric.ball (R j.val).center (R j.val).radius) :=
      (Metric.closedBall_subset_ball (by linarith only [hwide j.val, d₀.property])).trans subset_closure
    change Metric.closedBall (R j.val).center (2 * (R₂ j.val).radius) ⊆
      CenteredGaussianMenu.sourceInterior site (own j.val)
    rw [hRad₂]
    exact hSub.trans (R j.val).source
  obtain ⟨hTube, hCut, _⟩ := E₀₂.band_geometry_on_original_balls R₂ order hKept₂ hCollars₂ i idx
  have hPowD₀ : site.amplitude ^ (site.exponent / 2 - par.β) = (d₀ : ℝ) := by
    rw [hd₀Eq, hsiteExp, Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    congr 1; ring
  have hRootLe : Real.sqrt (site.amplitude ^ site.exponent) ≤ (d₀ : ℝ) := by
    rw [← hPowD₀, Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    have hEq : site.exponent * (1 / 2 : ℝ) = site.exponent / 2 := by ring
    rw [hEq]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.beta_pos])
  have hRadI : (R₂ i.val).radius = 32 * (d₀ : ℝ) :=
    originalSpatialSiteRoom_withDemand_radius (R i.val) T_unit (hSmooth (own i.val)) d₀ (hwide i.val)
  have hCapEq : ((E₀₂.gaussian R₂ order i).plan idx).tube.cap = 4 * (d₀ : ℝ) := by
    rw [hTube, hRadI]; ring
  have hWidthEq : E₀₂.width i.val = 16 * (d₀ : ℝ) := by
    rw [congrFun hKept₂ i.val, hRadI]; ring
  have hd₀LeCap : (d₀ : ℝ) ≤ ((E₀₂.gaussian R₂ order i).plan idx).tube.cap := by
    rw [hCapEq]; linarith only [d₀.property]
  refine ⟨hRootLe.trans hd₀One, hRootLe.trans hd₀LeCap, hPowD₀.le.trans hd₀LeCap, ?_⟩
  rw [hPowD₀, hWidthEq]
  have hmul := mul_le_mul_of_nonneg_right hCut d₀.property.le
  linarith only [hmul, d₀.property]

/-- **Exact Continuity Hypothesis (`smoothShape`) for `Neon2TwoPartitionJointLLL`**:
Proves `ContinuousOn (fun p => nominalPacketShape ... (Prod.fst p)) (nominalUnitChartCore ... (originalCutoffBody atlas chart i))`
directly from `nominalPacket_smooth` and `originalCutoffBody_source`. -/
theorem continuousOn_nominalPacketShape_on_unitChartCore
    {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : Incidence.MasterGroup.MasterChoices n}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    (fields : ReferencePulseFields (f := refF) weight weak)
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    (parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
    (basis₀ : Module.Basis (Fin n) ℝ (E n))
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (g : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (hcharts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hraw : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j))
    (hd : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (d j))
    (hsf : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (sf j))
    (hds : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ds j))
    (hsolved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (i : L) :
    ContinuousOn
      (fun p => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => (1 : ℝ)) B (spray := spray) parameter (fun a x => (fields.2.1 a x).2)
        (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => (1 : ℝ)) B parameter (fun a x => (fields.2.1 a x).2)
        (chart i) j₀ g (originalCutoffBody atlas chart i)) := by
  have hSmooth :=
    (nominalPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => (1 : ℝ))
      B (spray := spray) parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀
      fields.1 hraw hd hsf hds hsolved.2.1).1
  have hCut : tsupport (atlas.cutoff i) ⊆ (extChartAt 𝓘(ℝ, E n) (chart i)).target := by
    simpa only [← hcharts i] using atlas.supportCutoff i
  have hSrc : originalCutoffBody atlas chart i ⊆ (extChartAt 𝓘(ℝ, E n) (chart i)).source :=
    originalCutoffBody_source atlas chart i hCut
  refine hSmooth.continuousOn.comp continuous_fst.continuousOn ?_
  rintro p ⟨y, _, _, hFoot, a, t, _, _, _, _, hEq⟩
  rw [← hEq]
  exact ⟨(extChartAt 𝓘(ℝ, E n) (chart i)).map_source (hSrc hFoot), mem_univ _⟩

/-- **Exact Continuity Hypothesis (`ca`) for W3's `Neon2SlotConditioningClosure`**:
Proves `ContinuousOn (fun p => nominalPacketDerivative ... (Prod.fst p)) (nominalUnitChartCore ... (originalCutoffBody atlas chart i))`
directly from `(nominalPacket_smooth ...).2` and `originalCutoffBody_source`. -/
theorem continuousOn_nominalPacketDerivative_on_unitChartCore
    {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : Incidence.MasterGroup.MasterChoices n}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    (fields : ReferencePulseFields (f := refF) weight weak)
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    (parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
    (basis₀ : Module.Basis (Fin n) ℝ (E n))
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (g : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (hcharts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hraw : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j))
    (hd : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (d j))
    (hsf : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (sf j))
    (hds : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ds j))
    (hsolved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (i : L) :
    ContinuousOn
      (fun p => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => (1 : ℝ)) B (spray := spray) parameter (fun a x => (fields.2.1 a x).2)
        (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
        (fun _ _ => (1 : ℝ)) B parameter (fun a x => (fields.2.1 a x).2)
        (chart i) j₀ g (originalCutoffBody atlas chart i)) := by
  have hSmooth :=
    (nominalPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => (1 : ℝ))
      B (spray := spray) parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀
      fields.1 hraw hd hsf hds hsolved.2.1).2
  have hCut : tsupport (atlas.cutoff i) ⊆ (extChartAt 𝓘(ℝ, E n) (chart i)).target := by
    simpa only [← hcharts i] using atlas.supportCutoff i
  have hSrc : originalCutoffBody atlas chart i ⊆ (extChartAt 𝓘(ℝ, E n) (chart i)).source :=
    originalCutoffBody_source atlas chart i hCut
  refine hSmooth.continuousOn.comp continuous_fst.continuousOn ?_
  rintro p ⟨y, _, _, hFoot, a, t, _, _, _, _, hEq⟩
  rw [← hEq]
  exact ⟨(extChartAt 𝓘(ℝ, E n) (chart i)).map_source (hSrc hFoot), mem_univ _⟩

end Band1Geometry

/-! The two high-order band estimates are imported individually. -/

/-! ## Section 3: Arbitrary-Order `J₂` Room Template & Gaussian Coefficient Jets -/

section HighOrderRoomJets

/-- Pre-state slow template jet price at arbitrary order `J₂`, depending ONLY on
`(met, stemBudget, J₂, R_row, K_reader, pJ)`. -/
def twoBandSlowFee {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (stemBudget : ℝ) (J₂ : ℕ) (R_row K_reader pJ : ℝ) : ℝ :=
  let host := max (max stemBudget (max R_row R_row)) 2
  let col := (J₂.factorial : ℝ) * pJ * (1 + ((J₂ : ℝ) + 1) * host) ^ J₂
  let reader := ‖met.symm.toContinuousLinearMap‖ * ((J₂.factorial : ℝ) * K_reader * (1 + ((J₂ : ℝ) + 1) * R_row) ^ J₂)
  max col (max reader 1)

/-- Pre-state joint Gaussian coefficient price at arbitrary order `J₂` (already lifted through
`RadialGaussianReadings.joint_price` with `cap = 1`), depending ONLY on
`(n, r, stemBudget, J₂, R_row, gaussVal, gaussJetCost)`. -/
def twoBandJointFee (n : ℕ) (r stemBudget : ℝ) (J₂ : ℕ) (R_row gaussVal gaussJetCost : ℝ) : ℝ :=
  let host := max (max stemBudget (max R_row R_row)) 2
  let baseJoint := (J₂.factorial : ℝ) * gaussJetCost * (1 + ((J₂ : ℝ) + 1) * max (r * max (1 : ℝ) 1) host) ^ J₂
  radialMaterialJointFee n J₂ r gaussVal baseJoint

theorem twoBandSlowFee_ge_one {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (stemBudget : ℝ) (J₂ : ℕ) (R_row K_reader pJ : ℝ) :
    1 ≤ twoBandSlowFee met stemBudget J₂ R_row K_reader pJ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- **Arbitrary-Order `J₂` Room Template & Gaussian Jets**:
Given `(N, P, menu, W, room, labels, rawEq, same)` with `W.domain = P.window`, `P.window = Metric.ball y t`,
`menu.CommonPair ... (old, fast)`, and `(rowBound, derivBound, frameBound)` on `Metric.closedBall y (2 * t)`
at order `J₂` with `d₀ ≤ 2 * t` and `d₀ ≤ 1`, delivers ALL four Stage-2 room-level bounds on ALL of
`room.packet.window`: `hRawNorm`, `hRawMargin`, `hRawJet (J₂, d₀)`, and `hGaussJet (J₂, d₀)`. -/
theorem highOrder_room_template_and_gaussian_jets
    {n : ℕ} {M «ι» : Type u} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {basis₀ eb : Module.Basis (Fin n) ℝ (E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S} (hmetPos : ∀ v : S, v ≠ 0 → 0 < met v v)
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : Incidence.MasterGroup.MasterChoices n}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {refF : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := refF) weight weak}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := refF)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    {atlas : BufferedScalarAtlas «ι» n M} {chart : «ι» → M}
    {g : Reference.Draft.Metric n M}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))} {r : ℝ}
    (book : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb
      (fun _ _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ _ k => SignedPencils.P04.nativeSamplingUnitBall k) r)
    {δ₁ : ℝ} {hδ : 0 < δ₁} {hsmall : δ₁ ≤ r}
    (bank : book.Anchors δ₁ hδ hsmall)
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {xm : M} {angularScale : ℝ}
    {y : E n} {N : NormalMeanChart S (criticalDim n - n) site.reference (site.chart i) site.σ}
    {P : MaterialHaarRoom (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k)))
      (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k) N y}
    {hx : xm ∈ (extChartAt 𝓘(ℝ, E n) (chart i)).source}
    {stamp : HeldChartMark (E n) (n / 20)}
    {kernel : Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, E n) M) xm)}
    {frames : (u : M) → E ((2 * n - 1) - n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ, E n)) refF u}
    (menu : bank.HaarMenu hx stamp kernel frames P angularScale)
    {nominal : (S →L[ℝ] E (criticalDim n - n)) × (E n →L[ℝ] S →L[ℝ] E (criticalDim n - n))}
    {rawBound γ : ℝ}
    (W : menu.TemplateWindow bank hx stamp kernel frames nominal 3 rawBound γ)
    (hCommon : menu.CommonPair bank hx stamp kernel frames nominal)
    (hWdom : W.domain = P.window)
    {t : ℝ} (ht : 0 < t) (hPwin : P.window = Metric.ball y t)
    (hStress : N.stress = j₀) (hMet : N.metric = fun _ => met)
    (room : OriginalSpatialSiteRoom (h := criticalDim n - n) site i j₀ met
      (nativeRadialLaws (fun _ k => (volume : Measure (SignedPencils.P04.NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => SignedPencils.P04.nativeSamplingUnitBall k)) angularScale xm)
    (labels : Fin P.count ≃ Fin room.packet.count)
    (hSame : P.RadialGaussianReadings room.packet labels)
    (hWinEq : room.packet.window = P.window)
    (hRadEq : room.packet.samplingRadius = P.samplingRadius)
    (hRawEq : EqOn (room.packet.templateRaw ((menu.slots bank hx stamp kernel frames).trans labels))
      (P.templateRaw (menu.slots bank hx stamp kernel frames)) P.window)
    (J₂ : ℕ) (d₀ : {v : ℝ // 0 < v}) (hd₀Le : (d₀ : ℝ) ≤ 2 * t) (hd₀One : (d₀ : ℝ) ≤ 1)
    {R_row K_reader pJ gaussLam gaussVal gaussJetCost : ℝ}
    (hKnn : 0 ≤ K_reader) (hpJnn : 0 ≤ pJ) (hGJetNN : 0 ≤ gaussJetCost)
    (hRowPaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.row R_row)
    (hDerivPaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) (fderiv ℝ N.row) R_row)
    (hFramePaid : WeightedJetBound J₂ ⟨2 * t, by positivity⟩ (Metric.closedBall y (2 * t)) N.frame 2)
    (hReaderPaid : ∀ z ∈ P.window, FullMeanReaderJetPrice met J₂ K_reader (N.row z))
    (hWholeHaar : book.WholeHaarPrice δ₁ 3 J₂ pJ angularScale)
    (hGaussBounds : P.PolynomialGaussianBounds P.samplingRadius gaussLam gaussVal)
    (hGaussJets : book.GaussianJets δ₁ 3 J₂ gaussJetCost) :
    let slots := (menu.slots bank hx stamp kernel frames).trans labels
    (∀ z ∈ room.packet.window, ‖room.packet.templateRaw slots z‖ ≤ rawBound) ∧
    (∀ z ∈ room.packet.window, ∀ a, ∀ u : E n, ‖u‖ = 1 →
      let p := room.packet.templateRaw slots z a
      ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u) ∧
    WeightedJetBound J₂ d₀ room.packet.window (room.packet.templateRaw slots)
      (twoBandSlowFee met bank.stemBudget J₂ R_row K_reader pJ) ∧
    ∀ K ⊆ room.packet.window, room.packet.JointCoefficientPrice J₂ d₀ K
      (twoBandJointFee n r bank.stemBudget J₂ R_row gaussVal gaussJetCost) := by
  intro slots
  have hWinInBall : P.window ⊆ Metric.closedBall y (2 * t) := by
    rw [hPwin]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]))
  have hRowD₀ : WeightedJetBound J₂ d₀ P.window N.row R_row := by
    refine ⟨hRowPaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hRowPaid.2 k hk z (hWinInBall hz))
  have hDerivD₀ : WeightedJetBound J₂ d₀ P.window (fderiv ℝ N.row) R_row := by
    refine ⟨hDerivPaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hDerivPaid.2 k hk z (hWinInBall hz))
  have hFrameD₀ : WeightedJetBound J₂ d₀ P.window N.frame 2 := by
    refine ⟨hFramePaid.1, fun k hk z hz => ?_⟩
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d₀.property.le hd₀Le k) (norm_nonneg _)).trans
      (hFramePaid.2 k hk z (hWinInBall hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [hRawEq hzP]
    exact W.cost z (hWdom.symm ▸ hzP)
  · intro z hz a u hu
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [hRawEq hzP]
    exact W.margin z (hWdom.symm ▸ hzP) a u hu
  · have hOldRaw := W.raw_spatial_price bank hx stamp kernel frames hCommon hmetPos
      (fun _ _ => inferInstance) (fun _ k => SignedPencils.P04.nativeSamplingUnitBall_compact k)
      hStress (fun z _ => congrFun hMet z) (hWdom.symm.subset) d₀ J₂ R_row R_row 2 K_reader pJ
      hKnn hpJnn hWholeHaar hRowD₀ hDerivD₀ hFrameD₀ hReaderPaid
    refine ⟨hOldRaw.1, ?_⟩
    intro k hk z hz
    have hzP : z ∈ P.window := hWinEq ▸ hz
    rw [((hRawEq.eventuallyEq_of_mem (P.openWindow.mem_nhds hzP)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    exact hOldRaw.2 k hk z hzP
  · intro K hK
    have hKP : K ⊆ P.window := hWinEq ▸ hK
    have hRowK : WeightedJetBound J₂ d₀ K N.row R_row :=
      ⟨hRowD₀.1, fun k hk z hz => hRowD₀.2 k hk z (hKP hz)⟩
    have hDerivK : WeightedJetBound J₂ d₀ K (fderiv ℝ N.row) R_row :=
      ⟨hDerivD₀.1, fun k hk z hz => hDerivD₀.2 k hk z (hKP hz)⟩
    have hFrameK : WeightedJetBound J₂ d₀ K N.frame 2 :=
      ⟨hFrameD₀.1, fun k hk z hz => hFrameD₀.2 k hk z (hKP hz)⟩
    have hOldJoint := menu.common_coefficient_price bank hx stamp kernel frames nominal hCommon hmetPos
      hMet (hKP.trans P.inDomain) (fun z hz => W.row_near z (hWdom.symm ▸ hKP hz))
      3 (fun z hz => W.frame_bound z (hWdom.symm ▸ hKP hz))
      d₀ hd₀One J₂ R_row R_row 2 gaussJetCost hGJetNN hGaussJets hRowK hDerivK hFrameK
      1 zero_le_one (fun _ t ht => by simpa only [SignedPencils.P04.nativeSamplingUnitBall,
        Metric.mem_closedBall, dist_zero_right] using ht)
    have hCapR : P.samplingRadius ≤ r := menu.radius.le.trans menu.scale_le
    exact hSame.joint_price hRadEq J₂ d₀ hd₀One K hKP r gaussLam gaussVal _ _ hCapR hGaussBounds
      hOldJoint (radial_gaussian_joint_price_before_rooms n J₂ r gaussVal).choose_spec.1
      (radial_gaussian_joint_price_before_rooms n J₂ r gaussVal).choose_spec.2

end HighOrderRoomJets


end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
