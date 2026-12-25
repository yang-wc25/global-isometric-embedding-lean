import CriticalEmbedding.Feedback.Neon2TwoBandRoomTransport
import CriticalEmbedding.Coefficients.NativeMaterialNominalShell
import CriticalEmbedding.Coefficients.NativeReachedGaussianTables
import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder

/-!
# Band-1 Coarse Room Geometry & Joint-LLL Packet Continuity

Modular Section 1 extracted from `Neon2HighOrderRoomJets.lean`:
- `exists_wide_band1_cap`
- `exists_coarse_band1_partition`
- `admitsBand_coarse_band1`
- `continuousOn_nominalPacketShape_on_unitChartCore`
- `continuousOn_nominalPacketDerivative_on_unitChartCore`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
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
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.FundedGraph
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
  let α : ℝ := blockExponent stage / 640
  have hα : 0 < α := div_pos (blockExponent_pos stage) (by norm_num)
  let cap : ℝ := min 1 ((1 / 128 : ℝ) ^ α⁻¹)
  have hcapPos : 0 < cap := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨cap, hcapPos, min_le_left _ _, ?_⟩
  intro h hh hle
  have h1 : h ^ α ≤ 1 / 128 := by
    have hpow := Real.rpow_le_rpow hh.le (hle.trans (min_le_right _ _)) hα.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 128), inv_mul_cancel₀ hα.ne',
      Real.rpow_one] at hpow
    exact hpow
  have hSqrt : Real.sqrt (h ^ blockExponent stage) = h ^ (blockExponent stage / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hSplit : h ^ (blockExponent stage / 2) =
      h ^ (blockExponent stage / 2 - α) * h ^ α := by
    rw [← Real.rpow_add hh]
    congr 1; ring
  have hPosBase : 0 < h ^ (blockExponent stage / 2 - α) :=
    Real.rpow_pos_of_pos hh _
  rw [hSqrt, hSplit]
  have hStep : 256 * (h ^ (blockExponent stage / 2 - α) * h ^ α) ≤
      2 * h ^ (blockExponent stage / 2 - α) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hPosBase.le
    linarith
  linarith

/-- Build the Band-1 coarse partition `E₀c` at radius `32 * d₀` (width `16 * d₀`), preserving
`PhysicalBumps _ d₀`, `E₀c.width = fun x => (R_shrunk x).radius / 2`, and `(E₀c.equation _ i).domain ⊆ site.obs (own i.val)`. -/
theorem exists_coarse_band1_partition {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (d₀ : {t : ℝ // 0 < t}) (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (hObs : ∀ xm : M, (R xm).active ⊆ site.obs (own xm)) :
    let R_shrunk := fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])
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
theorem admitsBand_coarse_band1 {n : ℕ} {L M : Type*} {H : L → Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, H i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : ∀ i, H i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) tensor met
      (laws (own xm)) (bodies (own xm)) a xm)
    (T_unit : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (hSmooth : ∀ o : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (d₀ : {t : ℝ // 0 < t}) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (mul_pos (by norm_num) d₀.property) (by linarith only [hwide xm, d₀.property])))
    (hKept : E₀c.width = (fun x => (originalSpatialSiteRoom_shrinkRadius (R x) (32 * (d₀ : ℝ))
      (mul_pos (by norm_num) d₀.property) (by linarith only [hwide x, d₀.property])).radius / 2))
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
    {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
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
      (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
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
    {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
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
      (nominalUnitChartCore (f := refF) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight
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

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
