import CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourthBridge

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
open CriticalEmbedding.Feedback.Neon2UnconditionalGaussianEntrance
open CriticalEmbedding.Feedback.Neon2Stage0GaussianBridge
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
open CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth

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

/-! ## Section 2: First-Array-Only Arbitrary-Order Row & Frame Jet Bounds -/

section FirstArrayHighOrderRowFrame

/-- High-order first-array table without requiring `chartComparisonDemand` at order `N`. -/
def FirstArrayOrderAt {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {r : ℝ // 0 < r})
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → E (criticalDim n)) (μ L α ρ : ℝ) (r N : ℕ)
    (p : PhysicalIterationState (n := n) (M := M)) : Prop :=
  let w := p.width * p.amplitude ^ (B r).ε
  let σ := (s : ℝ) * μ
  let D := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  PhysicalAnalyticState A c s B g F μ L α ρ r p ∧
  ∀ i z, z ∈ A.observationSet c s i →
    ∀ j : ℕ, 2 ≤ j → j ≤ N →
      w ^ (j - 1) * ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s (B r).grade w μ F p.position D i) z‖ ≤ 1

/-- Drop-in replacement for `normalized_native_shape_budget_at_source_order` requiring ONLY
`FirstArrayOrderAt` (zero `chartComparisonDemand` hypothesis!). -/
theorem FirstArrayOrderAt.shape_budget {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]
    {atlas : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {r : ℝ // 0 < r}}
    (small : (s : ℝ) ≤ 1) {blocks : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → E (criticalDim n)} {μ L α low : ℝ} {stage order : ℕ}
    {state : PhysicalIterationState (n := n) (M := M)}
    (paid : FirstArrayOrderAt atlas c s blocks g F μ L α low stage order state)
    (m : ℕ) (grade : m + 1 ≤ order) (v : {r : ℝ // 0 < r})
    (unit : (v : ℝ) ≤ 1) (fit : m ≤ 1 ∨ (v : ℝ) ≤ state.width * state.amplitude ^ (blocks stage).ε)
    (i : «ι») (B : Set (E n)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width * state.amplitude ^ (blocks stage).ε
    let σ := (s : ℝ) * μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n → M)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x ∈ B, T x ∈ firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k ≤ m, ∀ x ∈ B, (v : ℝ) ^ k * (|μ⁻¹| * ‖iteratedFDeriv ℝ (k + 2) fn x‖) ≤ |μ⁻¹| * P) := by
  intro w σ current demand native pair Fbar fn T P
  have hw : 0 < w := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have tables := paid.1.native_tables small
  have pairEq : pair = smoothedCorrectionPair (blocks stage).grade ((s : ℝ) * w)
      atlas.part atlas.chart atlas.cutoff state.position demand :=
    smoothedCorrectionPair_eq_physical atlas c s (blocks stage).grade hw state.position demand
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  have source {t : ℕ} (ord : t ≤ m + 1) (ht : t ≤ order) (x : E n) (hx : x ∈ B) :
      (v : ℝ) ^ (t - 1) * ‖iteratedFDeriv ℝ t T x‖ ≤ P := by
    by_cases smallOrder : t ≤ 2
    · have bound : ‖iteratedFDeriv ℝ t T x‖ ≤ L := (tables.2.2 i x (observed hx)).2.1 t smallOrder
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le unit)).trans
        (bound.trans (le_max_left _ _))
    · have within : (v : ℝ) ≤ w := fit.resolve_left (by omega)
      have bound0 := paid.2 i x (observed hx) t (by omega) ht
      have hArr : physicalComparisonFirstArray atlas c s (blocks stage).grade w μ F state.position demand i = T := by
        dsimp only [physicalComparisonFirstArray, T, fn, Fbar]
        rw [pairEq]
      rw [hArr] at bound0
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within (t - 1))
        (norm_nonneg _)).trans bound0).trans (le_max_right _ _)
  refine ⟨fun x hx => (tables.2.2 i x (observed hx)).1, ⟨hP, ?_⟩, ?_⟩
  · intro k hk x hx
    have exponent : (v : ℝ) ^ k ≤ (v : ℝ) ^ (k - 1) :=
      pow_le_pow_of_le_one v.property.le unit (Nat.sub_le _ _)
    exact (mul_le_mul_of_nonneg_right exponent (norm_nonneg _)).trans
      (source (by omega) (by omega : k ≤ order) x hx)
  · intro k hk x hx
    have fromTable := source (by omega) (by omega : k + 1 ≤ order) x hx
    have h : (v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖ ≤ P := by
      simpa only [T, norm_iteratedFDeriv_fderiv, Nat.add_sub_cancel] using fromTable
    calc
      _ = |μ⁻¹| * ((v : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 2) fn x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- At `stage = 0`, combine `OriginalInstalledPositiveRows` (order `G ≥ order`) with
`exists_physicalComparisonFirstArray_perturbation_cap` (cap independent of `Fout`!) to obtain
`FirstArrayOrderAt` up to ANY `order ≤ G`. -/
theorem stage0_firstArrayOrderAt_of_positiveRows
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (order : ℕ) {guard : ℝ} (hguard : 0 ≤ guard) :
    ∃ cap > (0 : ℝ), cap < 1 ∧
      ∀ (centers : «ι» → E n) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
        (Fout : M → E (criticalDim n)) (hFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
        (μ L α : ℝ), 0 ≤ μ → μ ≤ 1 →
        (∀ i y, y ∈ atlas.observationSet centers s i → ∀ j : ℕ, 1 ≤ j → j ≤ order →
          ‖iteratedFDeriv ℝ (j + 1) (nativePosition (Fout ∘ ((atlas.chart i).symm : E n → M)) (centers i) s) y‖ ≤ 1 / 2) →
        ∀ (state : PhysicalIterationState (n := n) (M := M)),
          PhysicalAnalyticState atlas centers s blocks g Fout μ L α guard 0 state →
          state.amplitude ≤ cap →
          ‖state.low atlas centers s‖ ≤ guard →
          FirstArrayOrderAt atlas centers s blocks g Fout μ L α guard 0 order state := by
  obtain ⟨_, cap, _, hcapPos, hcapLt1, hPerturb⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap atlas (blocks 0).grade order (blocks 0).ε_pos hguard
  refine ⟨cap, hcapPos, hcapLt1, ?_⟩
  intro centers s hs Fout hFout μ L α hμ0 hμ1 hPosRows state hAnalytic hAmp hLow
  refine ⟨hAnalytic, ?_⟩
  intro i z hz j hj2 hjOrd
  obtain ⟨_, hb1, _, hRows⟩ := hPerturb state.amplitude state.width state.positive hAmp state.width_pos state.width_le_one
  have hRef : (state.width * state.amplitude ^ (blocks 0).ε) ^ (j - 1) *
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas centers s Fout i)) z‖ ≤ 1 / 2 := by
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet atlas centers s Fout hFout i z hz (j + 1) (Nat.succ_ne_zero j)]
    have hPow1 : (state.width * state.amplitude ^ (blocks 0).ε) ^ (j - 1) ≤ 1 :=
      pow_le_one₀ (mul_nonneg state.width_pos.le (Real.rpow_nonneg state.positive.le _)) hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hPow1).trans (hPosRows i z hz j (by omega) hjOrd)
  have hLowPos : ‖atlas.lowPosition centers s state.position state.smooth‖ ≤ guard := hLow
  exact (hRows centers s hs μ hμ0 hμ1 state.position state.smooth hLowPos).2 Fout hFout _ i j hj2 hjOrd z hz hRef

/-- At ANY `stage ≥ 1` (after `Fout`, `centers`, `s` are fixed), `exists_physicalComparisonFirstArray_cap`
immediately gives `FirstArrayOrderAt` up to ANY `order : ℕ`. -/
theorem later_firstArrayOrderAt_of_cap
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (centers : «ι» → E n) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fout : M → E (criticalDim n)) (hFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
    (stage order : ℕ) {guard : ℝ} (hguard : 0 ≤ guard) :
    ∃ cap > (0 : ℝ), cap < 1 ∧
      ∀ (μ L α : ℝ), 0 ≤ μ → μ ≤ 1 →
        ∀ (state : PhysicalIterationState (n := n) (M := M)),
          PhysicalAnalyticState atlas centers s blocks g Fout μ L α guard stage state →
          state.amplitude ≤ cap →
          ‖state.low atlas centers s‖ ≤ guard →
          FirstArrayOrderAt atlas centers s blocks g Fout μ L α guard stage order state := by
  obtain ⟨cap, hcapPos, hcapLt1, hCap⟩ :=
    exists_physicalComparisonFirstArray_cap atlas centers s hs Fout hFout (blocks stage).grade order
      (blocks stage).ε_pos hguard
  refine ⟨cap, hcapPos, hcapLt1, ?_⟩
  intro μ L α hμ0 hμ1 state hAnalytic hAmp hLow
  refine ⟨hAnalytic, ?_⟩
  intro i z hz j hj2 hjOrd
  exact hCap state.amplitude state.width state.positive hAmp state.width_pos state.width_le_one
    μ hμ0 hμ1 state.position state.smooth hLow _ j hj2 hjOrd i z hz

private theorem scaled_normal_space_eq {n : ℕ} {O : Set (E n)} (opened : IsOpen O)
    (F f₁ : E n → E (criticalDim n)) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0 < s) (offset : E (criticalDim n)) (centered : ∀ z, f₁ z = s⁻¹ • F z - offset) :
    ∀ z ∈ O, firstJetNormal (fderiv ℝ f₁ z) = firstJetNormal (fderiv ℝ F z) := by
  have all : f₁ = fun z => s⁻¹ • F z - offset := funext centered
  have first : EqOn (fderiv ℝ f₁) (fun z => s⁻¹ • fderiv ℝ F z) O := by
    intro z hz
    have hd := ((hF.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [all]
    exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  intro z hz
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨s⁻¹ • v, map_smul _ _ _⟩
  · rintro ⟨v, rfl⟩
    refine ⟨s • v, ?_⟩
    change s⁻¹ • (fderiv ℝ F z) (s • v) = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private theorem scaled_shape_row_eq {n qFrame : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    {O : Set (E n)} (opened : IsOpen O)
    (F f₁ : E n → E (criticalDim n)) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0 < s) (μ : ℝ) (offset : E (criticalDim n)) (centered : ∀ z, f₁ z = s⁻¹ • F z - offset)
    (U : E qFrame →L[ℝ] E (criticalDim n)) :
    let normRef := fun z => (firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp U
    let physRef := fun z => (firstJetNormal (fderiv ℝ F z)).starProjection.comp U
    let id₀ := fun _ : E n => ContinuousLinearMap.id ℝ (E qFrame)
    EqOn (physicalMaterialShapeRow tensor μ f₁ normRef id₀)
      (physicalMaterialShapeRow tensor (s * μ) F physRef id₀) O := by
  intro normRef physRef id₀ z hz
  have all : f₁ = fun z => s⁻¹ • F z - offset := funext centered
  have smooth : ContDiffOn ℝ ∞ f₁ O := by
    rw [all]; exact (hF.const_smul s⁻¹).sub contDiffOn_const
  have first : EqOn (fderiv ℝ f₁) (fun z => s⁻¹ • fderiv ℝ F z) O := by
    intro y hy
    have hd := ((hF.contDiffAt (opened.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [all]; exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  have secondReg : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen opened (m := ∞) (by simp)
  have second := (first.eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq
  have hd := ((secondReg.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have two : fderiv ℝ (fderiv ℝ f₁) z = s⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    second.trans (hd.const_smul s⁻¹).fderiv
  have same := scaled_normal_space_eq opened F f₁ hF s hs offset centered z hz
  have hRead : PhysicalRowReading tensor (s * μ) F physRef id₀
      (physicalMaterialShapeRow tensor μ f₁ normRef id₀) z := by
    intro u w
    rw [physicalMaterialShapeRow_read tensor μ f₁ normRef id₀ (smooth.contDiffAt (opened.mem_nhds hz)) u w]
    change μ⁻¹ • ((normRef z).comp (id₀ z)).adjoint
        ((firstJetNormal (fderiv ℝ f₁ z)).starProjection (fderiv ℝ (fderiv ℝ f₁) z u w)) =
      (s * μ)⁻¹ • ((physRef z).comp (id₀ z)).adjoint
        ((firstJetNormal (fderiv ℝ F z)).starProjection (fderiv ℝ (fderiv ℝ F) z u w))
    have hRefEq : normRef z = physRef z := by dsimp only [normRef, physRef]; rw [same]
    rw [hRefEq, same, two]
    simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_inv_rev]
  exact hRead.eq_material (hF.contDiffAt (opened.mem_nhds hz))

private theorem chart_immersion_of_contMDiff {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (F : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ (e.symm : E n → M)) e.target ∧
    ∀ z ∈ e.target, Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) z) := by
  refine ⟨fun z hz => (((smooth (e.symm z)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt, ?_⟩
  intro z hz
  have chart : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have inv : Injective (inverseChartTangent e z) :=
    (chart.symm.mfderiv_injective hz).comp (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.injective
  intro v w eq
  rw [fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) w] at eq
  exact inv ((imm (e.symm z)) ((tangentSpaceCastModel 𝓘(ℝ, E (criticalDim n)) (F (e.symm z))).injective eq))

private theorem jet_bound_of_positive_jets_and_center {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) {Ω B : Set X} (opened : IsOpen Ω) (sub : B ⊆ Ω) (conv : Convex ℝ B)
    (reg : ContDiffOn ℝ ∞ f Ω) {y : X} (center : y ∈ B) (unit : B ⊆ Metric.closedBall y 1)
    {baseBound firstBound highBound : ℝ} (atCenter : ‖f y‖ ≤ baseBound)
    (first : ∀ z ∈ B, ‖fderiv ℝ f z‖ ≤ firstBound) (J : ℕ) (v : {r : ℝ // 0 < r})
    (positiveJets : ∀ k, 0 < k → k ≤ J → ∀ z ∈ B, (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k f z‖ ≤ highBound) :
    WeightedJetBound J v B f (max (baseBound + firstBound) highBound) := by
  have hbase : 0 ≤ baseBound := (norm_nonneg _).trans atCenter
  have hfirst : 0 ≤ firstBound := (norm_nonneg _).trans (first y center)
  have upper : baseBound + firstBound ≤ max (baseBound + firstBound) highBound := le_max_left _ _
  refine ⟨(add_nonneg hbase hfirst).trans upper, ?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    have along := conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (reg.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
      first center hz
    have short : ‖z - y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using unit hz
    have delta : ‖f z - f y‖ ≤ firstBound := along.trans (mul_le_of_le_one_right hfirst short)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact (calc
      ‖f z‖ = ‖f z - f y + f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - f y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ baseBound + firstBound := by linarith only [delta, atCenter]).trans upper
  | succ k => exact (positiveJets _ (by omega) hk z hz).trans (le_max_right _ _)

private theorem jet_bound_of_eqOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {Ω Z : Set (E n)} {f₁ f₂ : E n → Y} {v : {r : ℝ // 0 < r}} {order : ℕ} {price : ℝ}
    (opened : IsOpen Ω) (inside : Z ⊆ Ω) (agree : EqOn f₁ f₂ Ω)
    (bound : WeightedJetBound order v Z f₂ price) :
    WeightedJetBound order v Z f₁ (1 + price) := by
  have larger : price ≤ 1 + price := by linarith
  refine ⟨bound.1.trans larger, ?_⟩
  intro k hk z hz
  rw [((agree.eventuallyEq_of_mem (opened.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (bound.2 k hk z hz).trans larger

/-- **Stage-0 Arbitrary-Order `J₂` Row & Frame Jets on the Sampled Band (ZERO circularity with `h₀`/`αt⁻¹`)**:
Replays `initial_elected_affine_row_frame_prices` + `InitialAffineFlightPrices.on_first_band` taking
ONLY `FirstArrayOrderAt` (no `chartComparisonDemand` beyond `quarticFeedbackOrder`!) and produces
`entry > 0` (before `h₀`) and `∀ H ≥ 0, ∃ maxμ > 0` (before `αt`) delivering `WeightedJetBound J₂`
for `N.row`, `fderiv ℝ N.row`, and `N.frame` on `Metric.closedBall y (2 * b * √(h^z₀))`. -/
theorem stage0_highOrder_affine_row_frame_on_band
    {n bCount : ℕ} {M «ι» : Type u} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (atlas : BufferedScalarAtlas «ι» n M)
    {collar : PrefixChartCollars atlas bCount} {patch : M → Set (E n)}
    (rooms : FundedPolarChartCover atlas collar patch)
    (g : Reference.Draft.Metric n M)
    (m₀ J₂ : ℕ) (hJ₂ : 1 ≤ J₂) (L₀ a₀ bill low U₀ A B K limit η b : ℝ)
    (hα : 0 < a₀) (hbill : 0 ≤ bill) (hlow : 0 ≤ low) (hU₀ : 0 ≤ U₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hlimit : 0 < limit) (hη : 0 < η) (hb : 0 < b) :
    ∃ entry > (0 : ℝ), entry ≤ 1 ∧
      ∀ H : ℝ, 0 ≤ H → ∃ maxμ > (0 : ℝ),
        ∀ (blocks : PhysicalTransferBlocks atlas) (order : ℕ),
          (blocks.block 0).grade = m₀ → max 1 (J₂ + 513) + 1 ≤ order →
          ∀ (centers : «ι» → E n) (width : {r : ℝ // 0 < r}) (small : (width : ℝ) ≤ 1) (μ : ℝ),
            0 < μ → μ ≤ maxμ →
          ∀ (F : M → E (criticalDim n)), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F →
          ∀ (state : PhysicalIterationState (n := n) (M := M)) (lowCheck : ℝ),
            FirstArrayOrderAt atlas centers width blocks.block g F μ L₀ a₀ lowCheck 0 order state →
            ‖state.low atlas centers width‖ ≤ low →
            PhysicalIterationStandard atlas centers width small blocks.block g F ((width : ℝ) * μ) 0 state →
            (blocks.block 0).ε = blockExponent 0 / 2048 →
            state.amplitude ≤ entry →
            let β := state.width * state.amplitude ^ (blocks.block 0).ε
            let native := TransferAtlas.ofBufferedScalarAtlas atlas centers width small
            let σ := (width : ℝ) * μ
            let current := installedPosition F state.position σ
            let demand := originalTransferDemand g current σ state.amplitude
            let pair := smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
              state.position demand
            let Fbar := installedPosition F pair.1 σ
            ∀ (a : M), a ∈ rooms.centers → let i := rooms.chart a
              let e := native.chart i
              let point := fun v : E n => centers i + (width : ℝ) • v
              let f₀ := nativePosition (F ∘ ((atlas.chart i).symm : E n → M)) (centers i) width
              ∀ y : E n, point y ∈ Metric.ball (atlas.chart i a) (rooms.radius a / 8) →
              (∀ z ∈ atlas.observationSet centers width i,
                ∀ k ≤ max 1 (J₂ + 513), ‖μ⁻¹ • iteratedFDeriv ℝ (k + 2) f₀ z‖ ≤ bill + 1 + (if k = 0 then H else 1)) →
              ∀ (actual : E n → E (criticalDim n - n) →L[ℝ] E (criticalDim n))
                (N : NormalMeanChart S (criticalDim n - n) Fbar e σ),
                ‖actual y‖ ≤ U₀ → ‖N.frame y‖ ≤ 1 → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
                ∀ metric : S ≃L[ℝ] StrongDual ℝ S, FullMetricRowJetPrice metric 1 K (N.row y) →
                ‖N.row y‖ ≤ A → ‖fderiv ℝ N.row y‖ ≤ B →
                ∀ (par : PhysicalFeedbackParameters n 0) (z₀ : ℝ), sampledFeedbackBand true par z₀ →
                let d := 2 * (b * Real.sqrt (state.amplitude ^ z₀))
                let E_ball := Metric.closedBall y d
                let motion := min η (min limit ((1 / 8) / (1 + |K|)))
                ∃ hd : 0 < d,
                  WeightedJetBound J₂ ⟨d, hd⟩ E_ball N.row (A + motion) ∧
                  WeightedJetBound J₂ ⟨d, hd⟩ E_ball (fderiv ℝ N.row) (B + motion) ∧
                  WeightedJetBound J₂ ⟨d, hd⟩ E_ball N.frame (1 + min 1 η) := by
  classical
  let qFrame := criticalDim n - n
  let I := max 1 (J₂ + 513)
  have hIpos : 1 ≤ I := le_max_left _ _
  obtain ⟨p₁, hp₁, selectLow⟩ := elected_original_frozen_positive_jet_prices (q₀ := qFrame)
    tensor atlas m₀ 1 a₀ L₀ bill low U₀ hα hbill hlow hU₀
  obtain ⟨pI, hpI, selectHigh⟩ := elected_original_frozen_positive_jet_prices (q₀ := qFrame)
    tensor atlas m₀ I a₀ L₀ bill low U₀ hα hbill hlow hU₀
  let P := max L₀ 1
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨c₁, hc₁, frame₁⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame 1 a₀ P hα hP
  obtain ⟨cI, hcI, frameI⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα hP
  let r₁ := max (A + p₁) p₁
  let rI := max (A + p₁) pI
  have hr₁ : 0 ≤ r₁ := hp₁.le.trans (le_max_right _ _)
  have hrI : 0 ≤ rI := hpI.le.trans (le_max_right _ _)
  let Λ := (B + r₁) * K
  have hΛ : 0 ≤ Λ := mul_nonneg (add_nonneg hB hr₁) hK
  let rate (d : ℕ) : ℝ := 1 + ((d : ℝ) + 1) * Λ
  have rateNN (d : ℕ) : 0 ≤ rate d := by dsimp only [rate]; positivity
  let rowLow : ℝ := 1 + rate 1 * r₁
  let rowHigh : ℝ := 1 + rate I * rI
  let frameLow : ℝ := 1 + rate 1 * (U₀ * c₁)
  let frameHigh : ℝ := 1 + rate I * (U₀ * cI)
  have hFLpos : 0 < frameLow := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN 1) (mul_nonneg hU₀ hc₁.le))
  have hFHpos : 0 < frameHigh := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN I) (mul_nonneg hU₀ hcI.le))
  obtain ⟨entry, hEntryPos, hEntryOne, flight⟩ := rooms.initial_gaussian_flight_threshold (g := g)
    J₂ rowLow rowHigh frameLow frameHigh K limit η b hFLpos.le hFHpos.le hlimit hη hb
  refine ⟨entry, hEntryPos, hEntryOne, ?_⟩
  intro H hH
  obtain ⟨amp₁, pa₁, smallJet⟩ := selectLow H hH
  obtain ⟨ampI, paI, largeJet⟩ := selectHigh H hH
  refine ⟨min amp₁ ampI, lt_min pa₁ paI, ?_⟩
  intro blocks order gradeEq enough centers width small μ posμ ampCap F smoothF state lowCheck
    source lowPaid standard expEq used β native σ current demand pair Fbar a ha i e point f₀
    y inner curvature actual N actualUpper frameUpper affine metric inverse atRow atFirst par z₀ band
    d E_ball motion
  obtain ⟨βpos, βone, upos, uβ, _, _, _, _, moments, _⟩ :=
    native_flight_interpolation_window standard expEq par z₀ band.floor
  obtain ⟨_, four, betaAtlas, test⟩ := flight blocks centers width small F μ state standard expEq used
  obtain ⟨tpos, du, _, rowCost, _, frameCost, charts⟩ := test par z₀ band
  have hd : 0 < d := mul_pos (by norm_num : 0 < (2 : ℝ)) tpos
  obtain ⟨_, obs⟩ := charts a ha y inner
  let O := Metric.ball y (4 * (β * state.amplitude ^ (blockExponent 0 / 1024)))
  have target : O ⊆ atlas.observationSet centers width i ∩ e.target := Metric.ball_subset_closedBall.trans obs
  have atO : y ∈ O := Metric.mem_ball_self (by linarith only [upos])
  have fit : O ⊆ Metric.closedBall y β :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  let one : {r : ℝ // 0 < r} := ⟨1, zero_lt_one⟩
  let scale : {r : ℝ // 0 < r} := ⟨β, βpos⟩
  let target₁ := Fbar ∘ (e.symm : E n → M)
  let offset := (width : ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n → M)) (centers i) width
  have centered : (fun z => (width : ℝ)⁻¹ • target₁ z - offset) = fn := by
    funext z; exact (smul_sub (width : ℝ)⁻¹ _ _).symm
  have obsAll : O ⊆ atlas.observationSet centers width i := fun _ hx => (target hx).1
  have lowSource := source.shape_budget small 1 (by omega) one le_rfl (Or.inl le_rfl) i O obsAll
  have highSource := source.shape_budget small I enough scale βone (Or.inr le_rfl) i O obsAll
  have cls : ∀ z ∈ O, fderiv ℝ fn z ∈ firstJets L₀ a₀ := lowSource.1
  have nativeTables := source.1.native_tables small
  have hPairEq : pair = smoothedCorrectionPair (blocks.block 0).grade ((width : ℝ) * β)
      atlas.part atlas.chart atlas.cutoff state.position demand :=
    smoothedCorrectionPair_eq_physical atlas centers width (blocks.block 0).grade βpos state.position demand
  have hFbarSmooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fbar := nativeTables.1
  have hFbarImm : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fbar x) := nativeTables.2.1
  obtain ⟨regTarget, immTarget⟩ := chart_immersion_of_contMDiff Fbar hFbarSmooth hFbarImm e (native.maximal i)
  have reg : ContDiffOn ℝ ∞ target₁ O := regTarget.mono (fun _ hx => (target hx).2)
  have normReg : ContDiffOn ℝ ∞ fn O := by
    rw [← centered]; exact (reg.const_smul _).sub contDiffOn_const
  have inj : ∀ z ∈ O, Injective (fderiv ℝ fn z) := by
    intro z hz u v heq
    by_contra hne
    have h : a₀ * ‖u - v‖ ≤ ‖fderiv ℝ fn z (u - v)‖ := (cls z hz).2 _
    rw [map_sub, heq, sub_self, norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef := fun z => (firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let physRef := fun z => (firstJetNormal (fderiv ℝ target₁ z)).starProjection.comp (actual y)
  let id₀ := fun _ : E n => ContinuousLinearMap.id ℝ (E qFrame)
  let normRow := physicalMaterialShapeRow tensor μ fn normRef id₀
  let rawRow := physicalMaterialShapeRow tensor σ target₁ physRef id₀
  have smoothRef : ContDiffOn ℝ ∞ normRef O :=
    (smooth_normal_projector fn Metric.isOpen_ball normReg inj).clm_comp contDiffOn_const
  have smoothNorm : ContDiffOn ℝ ∞ normRow O := smooth_physical_shape_row tensor μ fn Metric.isOpen_ball normReg
    normRef smoothRef (fun z _ v => (firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have sameRow : EqOn normRow rawRow O :=
    scaled_shape_row_eq tensor Metric.isOpen_ball target₁ fn reg width width.property μ offset
      (fun z => congrFun centered.symm z) (actual y)
  obtain ⟨change, fieldEq, frameEq⟩ := affine
  let mat := fun z : E n => ContinuousLinearMap.id ℝ (E qFrame) + change (z - y)
  have rowEq : EqOn N.row (fun z => (mat z).comp (normRow z)) O := by
    intro z hz
    rw [fieldEq]
    change (mat z).comp (rawRow z) = (mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn : EqOn N.frame (fun z => (normRef z).comp (mat z).adjoint) O := by
    intro z hz
    rw [frameEq]
    have plane := scaled_normal_space_eq Metric.isOpen_ball target₁ fn reg width width.property offset
      (fun w => congrFun centered.symm w) z hz
    change (physRef z).comp (mat z).adjoint = (normRef z).comp (mat z).adjoint
    simp only [normRef, physRef, plane]
  have N0 : N.row y = normRow y := by
    simpa only [mat, sub_self, map_zero, add_zero, ContinuousLinearMap.id_comp] using rowEq atO
  rw [← gradeEq] at smallJet largeJet
  have lowJet := smallJet centers width small β μ βpos βone betaAtlas posμ (ampCap.trans (min_le_left _ _))
    F state.position smoothF state.smooth lowPaid demand i O O one Metric.isOpen_ball Subset.rfl obsAll le_rfl
    (Or.inl le_rfl) normReg inj cls (fun z hz k kh => curvature z (obsAll hz) k (kh.trans hIpos)) (actual y) actualUpper
  have highJet := largeJet centers width small β μ βpos βone betaAtlas posμ (ampCap.trans (min_le_right _ _))
    F state.position smoothF state.smooth lowPaid demand i O O scale Metric.isOpen_ball Subset.rfl obsAll βone
    (Or.inr le_rfl) normReg inj cls (fun z hz k kh => curvature z (obsAll hz) k kh) (actual y) actualUpper
  have firstRef : ∀ z ∈ O, ‖fderiv ℝ normRow z‖ ≤ p₁ := by
    intro z hz
    simpa only [one, pow_one, one_mul, norm_iteratedFDeriv_one] using lowJet 1 (by decide) le_rfl z hz
  have ball₁ : O ⊆ Metric.closedBall y 1 := fit.trans (Metric.closedBall_subset_closedBall βone)
  have c0 : ‖normRow y‖ ≤ A := N0 ▸ atRow
  have bounds₁ : WeightedJetBound 1 one O normRow r₁ :=
    jet_bound_of_positive_jets_and_center normRow Metric.isOpen_ball Subset.rfl (convex_ball _ _) smoothNorm
      atO ball₁ c0 firstRef 1 one lowJet
  have boundsI : WeightedJetBound I scale O normRow rI :=
    jet_bound_of_positive_jets_and_center normRow Metric.isOpen_ball Subset.rfl (convex_ball _ _) smoothNorm
      atO ball₁ c0 firstRef I scale highJet
  have calibrated : ‖change‖ ≤ Λ := by
    have jets : fderiv ℝ (fun z => (mat z).comp (normRow z)) y = fderiv ℝ N.row y :=
      (rowEq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds atO)).fderiv_eq.symm
    have p := weighted_affine_slope_from_measured_jet metric normRow N.row y change Metric.isOpen_ball smoothNorm
      one 1 atO Subset.rfl ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one, one_mul] using atFirst) jets
    simpa only [one, one_mul, Λ] using p
  have slopeI : (scale : ℝ) * ‖change‖ ≤ Λ := (mul_le_of_le_one_left (norm_nonneg _) βone).trans calibrated
  have slope₁ : (one : ℝ) * ‖change‖ ≤ Λ := by simpa only [one, one_mul] using calibrated
  have lower (z : E n) (hz : z ∈ O) (v : E n) : a₀ * ‖v‖ ≤ ‖fderiv ℝ fn z v‖ := (cls z hz).2 v
  have frI := frameI scale O O Metric.isOpen_ball Subset.rfl fn normReg inj lower highSource.2.1
    (actual y) U₀ actualUpper y fit change Λ slopeI
  have ro₁ := weighted_affine_output_row normRow y change Metric.isOpen_ball smoothNorm one 1 Subset.rfl ball₁ bounds₁ slope₁
  have roI := weighted_affine_output_row normRow y change Metric.isOpen_ball smoothNorm scale I Subset.rfl fit boundsI slopeI
  have lowFee : WeightedJetBound 1 one O N.row rowLow := jet_bound_of_eqOn Metric.isOpen_ball Subset.rfl rowEq ro₁
  have highFee : WeightedJetBound I scale O N.row rowHigh := jet_bound_of_eqOn Metric.isOpen_ball Subset.rfl rowEq roI
  have frameFee : WeightedJetBound I scale O N.frame frameHigh := jet_bound_of_eqOn Metric.isOpen_ball Subset.rfl frameOn frI
  have rowSmooth : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine regTarget immTarget).mono
      (fun z hz => (target hz).2)
  have frameSmooth : ContDiffOn ℝ ∞ N.frame O :=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion tensor Fbar e σ y actual N affine regTarget immTarget).mono
      (fun z hz => (target hz).2)
  have positiveMotion : 0 < motion := lt_min hη (lt_min hlimit
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have hFields := first_flight_spatial_fields N.row N.frame y J₂ hJ₂ scale
    ⟨β * state.amplitude ^ (blockExponent 0 / 1024), upos⟩ ⟨d, hd⟩
    du uβ moments rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one hη)
    rowSmooth frameSmooth lowFee ⟨highFee.1, fun k hk => highFee.2 k (by omega)⟩
    ⟨frameFee.1, fun k hk => frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost
  exact ⟨hd, hFields.2.2.2.1, hFields.2.2.2.2.1, hFields.2.2.2.2.2⟩

section LaterStageHighOrder

variable {n : ℕ} {M «ι» : Type u} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- **Later-Stage (`stage ≥ 1`) Arbitrary-Order `J₂` Row & Frame Jets on the Sampled Band**:
Replays `reached_affine_row_on_sampled_band` + `reached_mtj_frame_on_sampled_band_with_orders` taking
ONLY `FirstArrayOrderAt` (no `chartComparisonDemand` beyond `quarticFeedbackOrder`!) at ANY `stage`
and ANY `J₂ ≥ 1`. Since `Fout, αt` are already fixed, its amplitude threshold `entry > 0` goes
straight into `extraCap stage`. -/
theorem later_highOrder_affine_row_frame_on_band
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : Incidence.MasterGroup.MasterChoices n}
    {ρ sf : Incidence.OldRows.OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (Incidence.FundedInventory.count n)) (Fin (Incidence.FundedInventory.colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * Incidence.FundedInventory.colors n) → ℝ}
    {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E := E n) f}
    {g g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
    {height : M → E ((n - 2) * (n - 1) / 2)} {hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n - 2) * (n - 1) / 2)) ∞ height}
    {s : ℝ} {dist : M → M → ℝ} {cb db : ℝ} {lim : M → ReferenceAmbient n}
    {χ : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {ratios : Fin «D».beforePulse → ℝ} {rp rt strength A fee ηp : ℝ} {u : M → ReferenceAmbient n}
    {place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
      ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code ratios rp rt strength).family A) A fee ηp u}
    {width : Fin «D».beforePulse → {r : ℝ // 0 < r}} {pulseWidth terminalWidth : {r : ℝ // 0 < r}}
    {doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n := n)
      ((realize (n := n)
        (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
        (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u
          (inventoryHeight «D» height) s place.immersive place.door weak (fun _ _ _ => fields.2.2.2.1 _ _))
        (referenceGraph u (inventoryHeight «D» height) s) width (fun i => A * ratios i) pulseWidth (A * rp)) k).F
      ((realize (n := n)
        (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
        (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u
          (inventoryHeight «D» height) s place.immersive place.door weak (fun _ _ _ => fields.2.2.2.1 _ _))
        (referenceGraph u (inventoryHeight «D» height) s) width (fun i => A * ratios i) pulseWidth (A * rp)) (k + 1)).F}
    {rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j)}
    {core : Incidence.FundedInventory.RetainedSite n («D».beforePulse + 1) → Set M}
    {copies : DenseRewrittenFunding.ClosedCopyPrograms «D».name core d ds}
    {atlas : BufferedScalarAtlas «ι» n M}
    {U : PrefixChartCollars atlas «D».beforePulse}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {rooms : FundedPolarChartCover atlas U (referencePolarPatch f)}
    {seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      place.smooth hh place.immersive place.door rooms names}
    {fund cap τ : ℝ} {blocks : PhysicalTransferBlocks atlas}
    (basis₀ : Module.Basis (Fin n) ℝ (E n)) (chart : «ι» → M)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1 ≤ strength) (rangeχ : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x = 1})
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B imm q)
    (hd : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (d h))
    (hsf : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (sf h))
    (hds : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ds h))
    (hw : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (weight h))
    (L α₀ : ℝ) (hα : 0 < α₀) :
    let H₁ := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code ratios rp rt strength
    let innerData := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
    let member₄ := fun (i : Fin 4) (x : M) (_ : M) => fields.2.2.2.1 i x
    let physicalHeight := inventoryHeight «D» height
    let columns := actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
    let valid := actualGraphColumns_valid innerData f u physicalHeight s place.smooth
    let α := fun i : Fin «D».beforePulse => A * ratios i
    let αp := A * rp
    let αt := A * rt
    let st := realize (n := n) innerData columns (referenceGraph u physicalHeight s) width α pulseWidth αp
    let carry := realize_carries innerData columns (referenceGraph u physicalHeight s) width α pulseWidth αp valid doors «D».beforePulse
    let speed := incomingPulseMark innerData columns (referenceGraph u physicalHeight s) (st «D».beforePulse) valid carry pulseWidth
    let time := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
    let table := electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B spray q time
    let lastLift := fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width α pulseWidth αp doors x)
    let ψ := originalPaidCopyWeight core copies
    let paidPhase := fun i : Fin («D».beforePulse + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i
    let paidStrength := paidHistoryStrength «D» χ strength (fun x => (speed x).val)
    let invoice := nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ table lastLift paidPhase paidStrength
    let paid := criticalHistoryColumns «D» h₇ columns
    let physical := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    let pre := historyMap (n := n) innerData paid physical width α pulseWidth αp («D».beforePulse + 1)
    let Fout := terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
      (fun i x => terminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
    let Local := Installation.TerminalMetricBudget.InstalledPacket.Window (Register n)
      (physicalTerminalLabels H₁) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
    ∃ Kfast > (0 : ℝ), ∀ (J₂ : ℕ), 1 ≤ J₂ → ∀ (stage : ℕ) (K tol η b : ℝ), 0 < η → 0 < b →
      ∃ entry > (0 : ℝ), ∀ (a : M), a ∈ rooms.centers →
        ∀ (centers : «ι» → E n) (start : Local)
          (small : (terminalWidth : ℝ) ≤ 1) (state : PhysicalIterationState (n := n) (M := M))
          (low : ℝ) (order : ℕ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth : ℝ) * αt) stage state →
        FirstArrayOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
        (blocks.block stage).ε = blockExponent stage / 2048 →
        J₂ + 514 ≤ order → state.amplitude ≤ entry →
        let i := rooms.chart a
        let pull := fun j : «ι» => ((atlas.chart j).symm : E n → M)
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
        let e := native.chart i
        let β := state.width * state.amplitude ^ (blocks.block stage).ε
        let σ := (terminalWidth : ℝ) * αt
        let Fn := installedPosition Fout state.position σ
        let Din := originalTransferDemand g Fn σ state.amplitude
        let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
          native.cutoff state.position Din
        let Fbar := installedPosition Fout pair.1 σ
        let prepared := alignNativeWindow ({start with t := τ, eOld := cap} : Local)
          (centers i) terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
        let startAt := withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
          (pull i) prepared (fun _ => fund) (fun _ => pulseWidth)
        let w₀ := withNativeTangentLift
          (carriedTerminalWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
            (fun y => lastLift (pull i y)) id id (fun j => paidPhase j ∘ pull i)
            (fun j => paidStrength j ∘ pull i) (pre ∘ pull i) startAt)
        let V := w₀.point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a / 8)
        let w := workingShapeWindow w₀ V V
        let frame := measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
          place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) w.point
        let f₀ := nativePosition (Fout ∘ pull i) (centers i) terminalWidth
        let f₁ := nativePosition (Fbar ∘ pull i) (centers i) terminalWidth
        let base := terminalCarrierFrame w frame
        let strength₁ := terminalHeldStrength frame w.C
        let moved := carrierTransportedFrame f₀ f₁ base
        let actual := fun z => (moved z).comp (strength₁ z)
        let field := originalSmoothedPolarOperator (width := width) (pulseWidth := pulseWidth)
          (names := names) (rooms := rooms) (seed := seed) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (rawSmooth := rawSmooth) (core := core)
          (copies := copies) (U := U) (fund := fund) (cap := cap) (τ := τ)
          (terminalWidth := terminalWidth) tensor blocks a centers start small stage state
        OriginalPolarColumnsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds)
          (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
          (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
        OriginalPolarInitialNormalsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds)
          (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
          (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
        ∀ y : E n, y ∈ V → ∀ (N : NormalMeanChart S (criticalDim n - n) Fbar e σ), y ∈ N.domain →
          AffineMeasuredShapeChart tensor Fbar e σ y actual N →
          N.row y = field y → fderiv ℝ N.row y = fderiv ℝ field y →
        ∀ metric : S ≃L[ℝ] StrongDual ℝ S, FullMetricRowJetPrice metric (J₂ + 513) K (field y) →
        let old := originalPolarTerminalModel (width := width) (pulseWidth := pulseWidth) (names := names)
          (rooms := rooms) (U := U) (seed := seed) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (terminalWidth := terminalWidth) tensor i a (centers i) y
        let fast := originalPolarFastOperator (width := width) (pulseWidth := pulseWidth) (names := names)
          (rooms := rooms) (U := U) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (terminalWidth := terminalWidth) tensor basis₀ (chart i) a (centers i) y
        _root_.dist (physicalShapeJetAt field y) (old, fast) < tol →
        ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
          sampledFeedbackBand true par x →
          let t := b * Real.sqrt (state.amplitude ^ x)
          let B₁ := Metric.closedBall y t
          ∃ ht : 0 < t,
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ N.row (tol + Kfast + η) ∧
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ (fderiv ℝ N.row) (tol + Kfast + η) ∧
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ N.frame 2 := by
  classical
  intro H₁ innerData member₄ physicalHeight columns valid α αp αt st carry speed time table lastLift
    ψ paidPhase paidStrength invoice paid physical pre Fout Local
  let qFrame := criticalDim n - n
  let P := max L 1
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Kfast, kp, priced⟩ := original_complete_first_pair_price (width := width) (pulseWidth := pulseWidth)
    (names := names) (rooms := rooms) (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q)
    (seeds := seeds) (doors := doors) (rawSmooth := rawSmooth) (U := U) (tensor := tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  obtain ⟨Kfast₂, _, buyUnscaled⟩ := reached_unscaled_affine_frame_price (width := width) (pulseWidth := pulseWidth)
    (names := names) (rooms := rooms) (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q)
    (seeds := seeds) (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
    (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (tensor := tensor) (blocks := blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  obtain ⟨gap, hgap, geometry⟩ := rooms.native_interpolation_collars
  refine ⟨max Kfast Kfast₂, kp.trans_le (le_max_left _ _), ?_⟩
  intro J₂ hJ₂ stage K tol η b hη hb
  let Kmax := max Kfast Kfast₂
  obtain ⟨C₁, _, buyRow₁⟩ := AffineMeasuredShapeChart.normalized_weighted_row (n := n) (qFrame := qFrame) (M := M)
    tensor 1 α₀ P hα hP
  obtain ⟨C₂, _, buyRow₂⟩ := AffineMeasuredShapeChart.normalized_weighted_row (n := n) (qFrame := qFrame) (M := M)
    tensor (J₂ + 513) α₀ P hα hP
  obtain ⟨Cf, hCfPos, frameBudget⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame J₂ α₀ P hα hP
  obtain ⟨Λ, hΛpos, Q₁, hQ, atState⟩ := buyUnscaled K tol
  let rowPrice := fun (j : ℕ) (p : ℝ) =>
    let V := ∑ i : Fin qFrame, ‖materialRowInsertion tensor i‖ *
      (2 ^ (max 1 j) * (((qFrame : ℝ) * 2) * p) * (|αt⁻¹| * P))
    (1 + ((j : ℝ) + 1) * ((tol + Kmax + V) * K)) * V
  let kernel := fixedSmoothingKernel (volume : Measure (E n)) 1 zero_lt_one 511
  let M₁ := rowPrice 1 C₁ * kernelGainConstant volume kernel J₂ +
    rowPrice (J₂ + 513) C₂ * kernelTailConstant volume kernel 512
  let fee := 1 + |M₁| + |rowPrice (J₂ + 513) C₂|
  let U₀ : ℝ := (qFrame : ℝ) * 2
  let Wf : ℝ := (1 + ((J₂ : ℝ) + 1) * Λ) * (U₀ * Cf)
  have hWf : 0 ≤ Wf := by
    have hΛnn : 0 ≤ Λ := hΛpos.le
    dsimp only [Wf, U₀]
    positivity
  let αexp := blockExponent stage / 1024
  let gain := physicalFeedbackMargin stage - αexp - blockExponent stage / 512
  have aPos : 0 < αexp := div_pos (blockExponent_pos stage) (by norm_num)
  have gPos : 0 < gain := by dsimp only [gain, αexp, physicalFeedbackMargin]; linarith only [blockExponent_pos stage]
  have hFee : 0 ≤ fee := by dsimp only [fee]; positivity
  let roomFee := min (gap / 4) (1 / 4)
  have roomPos : 0 < roomFee := lt_min (by linarith only [hgap]) (by norm_num)
  have targetPos : 0 < min 1 η := lt_min zero_lt_one hη
  have hMf : 0 ≤ b * (1 + Wf) := mul_nonneg hb.le (by linarith)
  obtain ⟨radCap, hRadCap, radiusFee⟩ := feedback_flight_radius_cap stage b Q₁ gap (min 1 η) hb hQ.le hgap targetPos
  let entryRow := min (fixedSourceThreshold 1 αexp roomFee) (fixedSourceThreshold (b * fee) gain (min η 1))
  let entryFrame := min radCap (fixedSourceThreshold (b * (1 + Wf)) gain (min 1 η))
  have hEntryRowPos : 0 < entryRow :=
    lt_min (fixedSourceThreshold_spec (by norm_num : 0 ≤ (1 : ℝ)) aPos roomPos).1
      (fixedSourceThreshold_spec (mul_nonneg hb.le hFee) gPos (lt_min hη zero_lt_one)).1
  have hEntryFramePos : 0 < entryFrame :=
    lt_min hRadCap (fixedSourceThreshold_spec hMf gPos targetPos).1
  refine ⟨min entryRow entryFrame, lt_min hEntryRowPos hEntryFramePos, ?_⟩
  intro a ha centers start small state low order standard source expEq gradeOK smallH
    i pull native e β σ Fn Din pair Fbar prepared startAt w₀ V w frame f₀ f₁ base strength₁ moved actual field
    column initial y inner N yN affine value deriv metric early old fast «near» par x label t B₁
  have smallRowH : state.amplitude ≤ entryRow := smallH.trans (min_le_left _ _)
  have smallFrameH : state.amplitude ≤ entryFrame := smallH.trans (min_le_right _ _)
  let u_sc := β * state.amplitude ^ αexp
  obtain ⟨bw, bu, uh, ub, rootPos, _, _, _, power, pay⟩ :=
    native_flight_interpolation_window standard expEq par x label.floor
  have th : 0 < t := mul_pos hb rootPos
  have qfee₁ : fee * (t / u_sc) ≤ min η 1 := by
    calc _ = (b * fee) * (Real.sqrt (state.amplitude ^ x) / u_sc) := by dsimp only [t]; ring
      _ ≤ _ := pay (b * fee) (mul_nonneg hb.le hFee) (min η 1) (lt_min hη zero_lt_one)
        (smallRowH.trans (min_le_right _ _))
  have oneFee : 1 ≤ fee := by
    dsimp only [fee]
    linarith only [abs_nonneg M₁, abs_nonneg (rowPrice (J₂ + 513) C₂)]
  have tu : t ≤ u_sc := (div_le_one uh).mp <|
    (le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee).trans (qfee₁.trans (min_le_right _ _))
  have single := native_interpolation_buffer_fee (w := 1) state.positive le_rfl (blockExponent_pos stage)
    roomPos (smallRowH.trans (min_le_left _ _))
  have feas : state.amplitude ^ αexp ≤ roomFee := by simpa only [one_mul] using single
  have smallRatio : state.amplitude ^ αexp ≤ 1 / 4 := feas.trans (min_le_right _ _)
  have smallRun : 4 * u_sc ≤ β := by
    have h := mul_le_mul_of_nonneg_left smallRatio bw.le
    dsimp only [u_sc]; linarith only [h]
  have shifted : u_sc ≤ gap / 4 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le αexp) bu).trans (feas.trans (min_le_left _ _))
  have reach : 4 * u_sc ≤ gap := by linarith only [shifted]
  obtain ⟨_, opCol, roomOK, collar⟩ := geometry a ha centers terminalWidth small
  let O := Metric.ball y (4 * u_sc)
  have target : O ⊆ atlas.observationSet centers terminalWidth i ∩ e.target :=
    fun _ hz => roomOK (collar (4 * u_sc) reach y inner (Metric.ball_subset_closedBall hz))
  have hy : y ∈ O := Metric.mem_ball_self (by linarith only [uh])
  have window : O ⊆ Metric.closedBall y β := fun _ hz => Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hz).le.trans smallRun)
  have wunit : O ⊆ Metric.closedBall y 1 := window.trans (Metric.closedBall_subset_closedBall bu)
  have fastCost : ‖fast‖ ≤ Kmax := ((priced terminalWidth a (centers i) y inner).2).trans (le_max_left _ _)
  have dnear : ‖fderiv ℝ field y - fast‖ ≤ tol := by
    rw [← dist_eq_norm]; exact (le_max_right (_root_.dist (field y) old) _).trans «near».le
  have cost : ‖fderiv ℝ field y‖ ≤ tol + Kmax := by
    calc _ = ‖(fderiv ℝ field y - fast) + fast‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add dnear fastCost
  -- Build `lower : WeightedJetBound 1 ⟨1, _⟩ O N.row (rowPrice 1 C₁)` and
  -- `upper : WeightedJetBound (J₂ + 513) ⟨β, bw⟩ O N.row (rowPrice (J₂ + 513) C₂)` from `FirstArrayOrderAt.shape_budget`!
  have tables := source.1.native_tables small
  have hSmoothFbar : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fbar := tables.1
  have hImmFbar : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fbar x) := tables.2.1
  obtain ⟨hsF, injF⟩ := chart_immersion_of_contMDiff Fbar hSmoothFbar hImmFbar e (native.maximal i)
  let G := Fbar ∘ (e.symm : E n → M)
  let off := (terminalWidth : ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  have centered : (fun z => (terminalWidth : ℝ)⁻¹ • G z - off) = f₁ := by
    funext z; exact (smul_sub (terminalWidth : ℝ)⁻¹ _ _).symm
  have hBud1 := source.shape_budget small 1 (by omega) ⟨1, zero_lt_one⟩ le_rfl (Or.inl le_rfl) i O (fun _ hz => (target hz).1)
  have hBudHi := source.shape_budget small (J₂ + 513) (by omega) ⟨β, bw⟩ bu (Or.inr le_rfl) i O (fun _ hz => (target hz).1)
  have injF1 : ∀ z ∈ O, Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (hBud1.1 z hz).2 (u₁ - u₂)
    change α₀ * ‖u₁ - u₂‖ ≤ ‖fderiv ℝ f₁ z (u₁ - u₂)‖ at bound
    rw [map_sub, eq, sub_self, norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let baseAt := (base y).comp (strength₁ y)
  have col (k : Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1 : ℝ))‖ ≤ 2 := (column k y inner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have capActual : ‖actual y‖ ≤ U₀ := by
    have same : actual y = (GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection
      (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by ext v; rfl
    rw [same]
    simpa only [U₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using through.2
  have hHnn : 0 ≤ |αt⁻¹| * P := mul_nonneg (abs_nonneg _) hP
  have early₁ : FullMetricRowJetPrice metric 1 K (field y) :=
    ⟨early.1, early.2.1, early.2.2.1, fun j hj => early.2.2.2 j (by omega)⟩
  have lower : WeightedJetBound 1 ⟨1, zero_lt_one⟩ O N.row (rowPrice 1 C₁) := by
    have p := buyRow₁ ⟨1, zero_lt_one⟩ terminalWidth αt Fbar e off O O Metric.isOpen_ball Subset.rfl
      (hsF.mono (fun _ hz => (target hz).2)) (by simpa only [centered] using injF1)
      (by simpa only [centered] using fun z hz => (hBud1.1 z hz).2)
      (by simpa only [centered] using hBud1.2.1) (|αt⁻¹| * P) hHnn
      (by simpa only [centered] using hBud1.2.2) y hy wunit actual U₀ capActual N affine metric K
      (value.symm ▸ early₁) field (tol + Kmax) deriv (by simpa only [one_mul] using cost)
    simpa only [rowPrice, max_self, U₀] using p
  have upper : WeightedJetBound (J₂ + 513) ⟨β, bw⟩ O N.row (rowPrice (J₂ + 513) C₂) := by
    have hMaxEq : max 1 (J₂ + 513) = J₂ + 513 := by omega
    have p := buyRow₂ ⟨β, bw⟩ terminalWidth αt Fbar e off O O Metric.isOpen_ball Subset.rfl
      (hsF.mono (fun _ hz => (target hz).2)) (by simpa only [centered] using injF1)
      (by simpa only [centered] using fun z hz => (hBudHi.1 z hz).2)
      (by simpa only [centered, hMaxEq] using hBudHi.2.1) (|αt⁻¹| * P) hHnn
      (by simpa only [centered, hMaxEq] using hBudHi.2.2) y hy window actual U₀ capActual N affine metric K
      (value.symm ▸ early) field (tol + Kmax) deriv
      ((mul_le_of_le_one_left (norm_nonneg _) bu).trans cost)
    simpa only [rowPrice, U₀] using p
  -- Row & derivative bounds via `normal_row_price_on_refined_ball` + `normal_derivative_on_feedback_ball`
  have smRow : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine hsF injF).mono
      (fun _ hz => (target hz).2)
  have valFirst (z : E n) (hz : z ∈ O) : ‖fderiv ℝ N.row z‖ ≤ rowPrice 1 C₁ := by
    simpa only [one_pow, one_mul, norm_iteratedFDeriv_one] using lower.2 1 le_rfl z hz
  have qfee := qfee₁.trans (min_le_left _ _)
  have denom₁ : 1 + M₁ ≤ fee := by
    dsimp only [fee]; linarith only [le_abs_self M₁, abs_nonneg (rowPrice (J₂ + 513) C₂)]
  have fine : (1 + M₁) * (t / u_sc) ≤ η :=
    (mul_le_mul_of_nonneg_right denom₁ (div_nonneg th.le uh.le)).trans qfee
  let Rhi := rowPrice (J₂ + 513) C₂
  have oldFee : ‖old‖ ≤ Kmax := ((priced terminalWidth a (centers i) y inner).1).trans (le_max_left _ _)
  have atY : ‖N.row y‖ ≤ tol + Kmax := by
    rw [value]
    have d0 : ‖field y - old‖ ≤ tol := by
      rw [← dist_eq_norm]; exact (le_max_left _ (_root_.dist (fderiv ℝ field y) fast)).trans «near».le
    calc _ = ‖(field y - old) + old‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add d0 oldFee
  have inO : Metric.closedBall y u_sc ⊆ O := fun z hz => show _root_.dist z y < 4 * u_sc from
    lt_of_le_of_lt hz (by linarith only [uh])
  have paidRow : WeightedJetBound (max 1 J₂) ⟨β, bw⟩ (Metric.closedBall y u_sc) N.row Rhi :=
    ⟨upper.1, fun j hj z hz => upper.2 j (by omega) z (inO hz)⟩
  have dF := fun z (hz : z ∈ Metric.closedBall y u_sc) =>
    (smRow.contDiffAt (Metric.isOpen_ball.mem_nhds (inO hz))).differentiableAt (by simp)
  have rr := normal_row_price_on_refined_ball N.row y J₂ ⟨β, bw⟩ u_sc uh Rhi paidRow dF (tol + Kmax) η atY hη
  have ok : 1 + Rhi ≤ fee := by
    dsimp only [fee, Rhi]; linarith only [abs_nonneg M₁, le_abs_self (rowPrice (J₂ + 513) C₂)]
  have smallRow : (1 + Rhi) * (t / β) ≤ η :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub) (by linarith only [upper.1] : 0 ≤ 1 + Rhi)).trans
      (mul_le_mul_of_nonneg_right ok (div_nonneg th.le uh.le))).trans qfee
  have smallMul : t * (1 + Rhi) ≤ η * β := (div_le_iff₀ bw).mp (by
    calc t * (1 + Rhi) / β = (1 + Rhi) * (t / β) := by ring
      _ ≤ η := smallRow)
  have rowResult := rr.2 ⟨t, th⟩ (le_min tu (le_min (tu.trans ub)
    ((le_div_iff₀ (by linarith only [upper.1] : 0 < 1 + Rhi)).mpr smallMul)))
  have derivResult := normal_derivative_on_feedback_ball N.row y J₂ hJ₂ ⟨β, bw⟩ ⟨u_sc, uh⟩ ⟨t, th⟩ tu power
    (rowPrice 1 C₁) (tol + Kmax) Rhi η hη smRow valFirst lower.1 (deriv.symm ▸ cost) upper fine
  -- Frame bound `WeightedJetBound J₂ ⟨t, th⟩ B₁ N.frame 2` via `frameBudget` + `reached_unscaled_affine_frame_price`
  let O_col := (fun z : E n => centers i + (terminalWidth : ℝ) • z) ⁻¹'
    Metric.ball (atlas.chart i a) (rooms.radius a / 4)
  have yOcol : y ∈ O_col := collar 0 hgap.le y inner (Metric.mem_closedBall_self le_rfl)
  obtain ⟨l_aff, _, frameEq, slopeL, _, around⟩ := atState a centers start small stage state low
    source.1 column O_col opCol roomOK y inner yOcol N affine value deriv metric early₁ «near»
  obtain ⟨_, unitT, withinT, feeFrame⟩ :=
    radiusFee state.positive state.small.le (smallFrameH.trans (min_le_left _ _)) label.floor
  have retain : B₁ ⊆ O_col := collar t withinT y inner
  obtain ⟨_, lipFrame⟩ := around t th.le unitT retain
  have oscFrame (z : E n) (hz : z ∈ B₁) : ‖N.frame z - N.frame y‖ ≤ min 1 η :=
    (lipFrame z hz).trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hQ.le).trans feeFrame)
  have paidF : (1 + Wf) * (t / u_sc) ≤ min 1 η := by
    calc _ = (b * (1 + Wf)) * (Real.sqrt (state.amplitude ^ x) / u_sc) := by dsimp only [t]; ring
      _ ≤ _ := pay (b * (1 + Wf)) hMf (min 1 η) targetPos (smallFrameH.trans (min_le_right _ _))
  have wholeF : (1 + Wf) * (t / β) ≤ min 1 η :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub) (by linarith only [hWf])).trans paidF
  have ratioF : t / β ≤ 1 :=
    (le_mul_of_one_le_left (div_nonneg th.le bw.le) (by linarith only [hWf] : 1 ≤ 1 + Wf)).trans
      (wholeF.trans (min_le_left _ _))
  have fitsF : t ≤ β := (div_le_one bw).mp ratioF
  have hBudJ := source.shape_budget small J₂ (by omega) ⟨β, bw⟩ bu (Or.inr le_rfl) i O_col (fun _ hz => (roomOK hz).1)
  have sfCol : ContDiffOn ℝ ∞ f₁ O_col := by
    rw [← centered]
    exact ((hsF.mono (fun _ hz => (roomOK hz).2)).const_smul _).sub contDiffOn_const
  have injCol : ∀ z ∈ O_col, Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (hBudJ.1 z hz).2 (u₁ - u₂)
    change α₀ * ‖u₁ - u₂‖ ≤ ‖fderiv ℝ f₁ z (u₁ - u₂)‖ at bound
    rw [map_sub, eq, sub_self, norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let refN := fun z => (firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp (actual y)
  let A_aff := fun z => (ContinuousLinearMap.id ℝ (E qFrame) + l_aff (z - y)).adjoint
  have sameFrame : EqOn N.frame (fun z => (refN z).comp (A_aff z)) O_col := by
    intro z hz
    rw [frameEq]
    have plane := scaled_normal_space_eq opCol G f₁ (hsF.mono (fun _ h => (roomOK h).2))
      terminalWidth terminalWidth.property off (fun w => congrFun centered.symm w) z hz
    simp only [refN, A_aff, plane]
  have fullF := frameBudget ⟨β, bw⟩ O_col B₁ opCol retain f₁ sfCol injCol
    (fun z hz v => (hBudJ.1 z (retain hz)).2 v)
    ⟨hBudJ.2.1.1, fun k hk z hz => hBudJ.2.1.2 k hk z (retain hz)⟩
    (actual y) U₀ capActual y (Metric.closedBall_subset_closedBall fitsF) l_aff Λ
    ((mul_le_of_le_one_left (norm_nonneg l_aff) bu).trans slopeL)
  obtain ⟨_, centerUpper, _⟩ := reached_polar_normal_frame_two_sided
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (hh := hh) (place := place)
    (seed := seed) (spray := spray) (q := q) (seeds := seeds) (rawSmooth := rawSmooth)
    (core := core) (copies := copies) (U := U) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (tensor := tensor) a centers start Fbar hSmoothFbar hImmFbar
    small y initial inner σ N yN affine
  have frameBound : WeightedJetBound J₂ ⟨t, th⟩ B₁ N.frame 2 := by
    refine ⟨by norm_num, ?_⟩
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      have tri := norm_add_le (N.frame z - N.frame y) (N.frame y)
      rw [sub_add_cancel] at tri
      linarith only [tri, centerUpper, (oscFrame z hz).trans (min_le_left _ _)]
    | succ k =>
      have hβ : β ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖ ≤ Wf := by
        rw [((sameFrame.eventuallyEq_of_mem (opCol.mem_nhds (retain hz))).iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
        exact fullF.2 (k + 1) hk z hz
      have smaller : (t / β) ^ (k + 1) ≤ t / β := by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg th.le bw.le) ratioF (Nat.zero_lt_succ k)
      have hstep : t ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖ ≤ min 1 η := by
        calc _ = (t / β) ^ (k + 1) * (β ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖) := by
              rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ bw.ne']
          _ ≤ (t / β) ^ (k + 1) * Wf := mul_le_mul_of_nonneg_left hβ (pow_nonneg (div_nonneg th.le bw.le) _)
          _ ≤ (t / β) * Wf := mul_le_mul_of_nonneg_right smaller hWf
          _ ≤ (1 + Wf) * (t / β) := by nlinarith only [div_nonneg th.le bw.le]
          _ ≤ min 1 η := wholeF
      exact (hstep.trans (min_le_left _ _)).trans (by norm_num)
  exact ⟨th, rowResult.2, derivResult.2, frameBound⟩

end LaterStageHighOrder

end FirstArrayHighOrderRowFrame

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

#print axioms exists_wide_band1_cap
#print axioms exists_coarse_band1_partition
#print axioms admitsBand_coarse_band1
#print axioms continuousOn_nominalPacketShape_on_unitChartCore
#print axioms FirstArrayOrderAt.shape_budget
#print axioms stage0_firstArrayOrderAt_of_positiveRows
#print axioms later_firstArrayOrderAt_of_cap
#print axioms stage0_highOrder_affine_row_frame_on_band
#print axioms later_highOrder_affine_row_frame_on_band
#print axioms highOrder_room_template_and_gaussian_jets

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
