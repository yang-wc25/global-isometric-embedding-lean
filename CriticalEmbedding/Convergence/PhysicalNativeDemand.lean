import CriticalEmbedding.Convergence.PhysicalStressComparison
import CriticalEmbedding.Convergence.PhysicalComparisonUnits
import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# The actual demand in native normal-correction units

For the physical placement `F + (s*μ) W`, the native correction sees the
prescribed tensor divided by `(s*μ)²`. The two tangent slots of its native
chart cancel that spatial factor. The smoothed demand is still the tensor
component of the same coupled pair; it is not identified with the metric
error of the smoothed placement.

The quantitative statement below derives its entire finite-order table
from the standardized original tensor and the protected low position.
The price is the existing kernel gain price and contains no inverse power
of the spatial scale. The row criterion in PhysicalStressComparison now
accepts precisely this demand.
-/

noncomputable section

open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) nativeDemandFormNorm {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local instance nativeDemandChartFormNormedAddCommGroup : NormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ))
local instance nativeDemandChartFormNormedSpace : NormedSpace ℝ (ChartForm X) :=
  inferInstanceAs (NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ))

local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- Multiplication by the operation amplitude removes only that
normalization, leaving the prescribed residual of the very same map. -/
theorem chartComparisonDemand_original_eq (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ : ℝ) {h : ℝ} (hh : 0 < h)
    (e : OpenPartialHomeomorph M X) (z : X) :
    chartComparisonDemand h e (originalTransferDemand g F μ h) z =
      chartHistoryTensor g μ F e z := by
  have eq : chartTensorField e (originalTransferDemand g F μ h).val =
      h⁻¹ • chartHistoryTensor g μ F e := by
    change chartTensorField e (h⁻¹ • ((μ^2)⁻¹ • originalResidual g F)) = _
    simp only [chartTensorField_smul, chartHistoryTensor]
  unfold chartComparisonDemand
  rw [eq]
  change h • (h⁻¹ • chartHistoryTensor g μ F e z) = chartHistoryTensor g μ F e z
  rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

/-- Both covariant slots are retained. In native coordinates the actual
input is the physical-chart original residual divided by the native slope. -/
theorem chartComparisonDemand_native_original_eq (g : Reference.Draft.Metric n M)
    (F : M → Y) (μ : ℝ) {h : ℝ} (hh : 0 < h)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {z : X}
    (hz : z ∈ (nativeChart e c s).target) :
    chartComparisonDemand h (nativeChart e c s)
      (originalTransferDemand g F ((s : ℝ)*μ) h) z =
      chartHistoryTensor g μ F e (c + (s : ℝ) • z) := by
  rw [chartComparisonDemand_original_eq g F ((s : ℝ)*μ) hh]
  exact physicalMultiplier_nativeHistory g F μ e he c s hz

/-- The chart demand scales in its actual tangent fibers. -/
theorem chartComparisonDemand_rescale (h t : ℝ) (e : OpenPartialHomeomorph M X)
    («D» : Demand) (z : X) :
    chartComparisonDemand h e (rescaleDemand t «D») z =
      t • chartComparisonDemand h e «D» z := by
  unfold chartComparisonDemand
  change h • chartTensorField e (t • «D».val) z = _
  rw [chartTensorField_smul]
  exact smul_comm h t _

/-- The native pair and the pair using `s W` in physical slope units have
the same placement. Their tensor demands differ by exactly `s²`. This is
an equality of the two genuine pairs, including their position entries. -/
theorem physicalNativeDemand_pair_units (A : BufferedScalarAtlas «ι» n M)
    (g : Reference.Draft.Metric n M) (F W : M → Y)
    (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (h width : ℝ) (m : ℕ) :
    let current := installedPosition F W ((s : ℝ)*μ)
    let native := smoothedCorrectionPair m width A.part A.chart A.cutoff W
      (originalTransferDemand g current ((s : ℝ)*μ) h)
    let physical := smoothedCorrectionPair m width A.part A.chart A.cutoff ((s : ℝ) • W)
      (originalTransferDemand g current μ h)
    physical.1 = (s : ℝ) • native.1 ∧
      installedPosition F physical.1 μ = installedPosition F native.1 ((s : ℝ)*μ) ∧
      ∀ (e : OpenPartialHomeomorph M X) z,
        chartComparisonDemand h e physical.2 z =
          (s : ℝ)^2 • chartComparisonDemand h e native.2 z := by
  intro current native physical
  have same : physical = ((s : ℝ) • native.1, rescaleDemand ((s : ℝ)^2) native.2) := by
    dsimp only [physical]
    rw [originalTransferDemand_change_units g current s hμ h]
    exact smoothedCorrectionPair_change_units A m width (s : ℝ) W
      (originalTransferDemand g current ((s : ℝ)*μ) h)
  refine ⟨congrArg Prod.fst same, ?_, ?_⟩
  · rw [congrArg Prod.fst same]
    exact installedPosition_change_units F native.1 (s : ℝ) μ
  · intro e z
    rw [congrArg Prod.snd same]
    exact chartComparisonDemand_rescale h ((s : ℝ)^2) e native.2 z

private theorem nativeDemand_jet_norm_smul {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (a : ℝ) (T : U [×k]→L[ℝ] V) : ‖a • T‖ = |a| * ‖T‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- The amplitude factor is exact in every tensor jet. -/
theorem chartComparisonDemand_jet_norm (h : ℝ) (hh : 0 ≤ h)
    («D» : Demand) (e : OpenPartialHomeomorph M X) (z : X) (k : ℕ)
    (regular : ContDiffAt ℝ k (chartTensorField e «D».val) z) :
    ‖iteratedFDeriv ℝ k (fun y ↦ chartComparisonDemand h e «D» y) z‖ =
      h * ‖iteratedFDeriv ℝ k (chartTensorField e «D».val) z‖ := by
  change ‖iteratedFDeriv ℝ k (h • chartTensorField e «D».val) z‖ = _
  rw [iteratedFDeriv_const_smul_apply regular, nativeDemand_jet_norm_smul, abs_of_nonneg hh]

/-- The complete normalized native demand table is generated from the
actual incoming class. The same finite price applies at every spatial
scale and every chart origin; only the already fixed block prices and low
radius occur in it. -/
theorem nativeComparisonDemand_high_jets (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (B : TransferBlock) (m : ℕ) (hm : B.grade ≤ m)
    (g : Reference.Draft.Metric n M) (F W : M → Y)
    (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W)
    (μ h u L : ℝ) (hh : 0 < h) (hu : 0 < u) (hu1 : u ≤ 1) (hL : 0 ≤ L)
    (entry : h ≤ physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) B)
    (standard : StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) B
      g F W ((s : ℝ)*μ) h u)
    (low : ‖A.lowPosition c s W hW‖ ≤ L)
    (i : «ι») (z : X) (hz : z ∈ A.observationSet c s i)
    (observe : ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) B m
      (A.nativeCharts c s i) z) :
    let D := originalTransferDemand g (installedPosition F W ((s : ℝ)*μ)) ((s : ℝ)*μ) h
    let width := u * h^B.ε
    let pair := smoothedCorrectionPair B.grade ((s : ℝ)*width) A.part A.chart A.cutoff W «D»
    ∀ k ≤ m, width^k * ‖iteratedFDeriv ℝ k
      (fun y ↦ chartComparisonDemand h (A.nativeCharts c s i) pair.2 y) z‖ ≤
        h * exitGainPrice (n := n) B m L := by
  intro «D» width pair
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have cutoff := TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one A hA c s hs
  have lowRows := (A.lowPosition_norm_le_iff c s W hW hL).mp low
  have lowWindow : ∀ a, ∀ k ≤ 3, ∀ y ∈ atlasTaylorWindow G.part G.chart a G.radius,
      ‖iteratedFDeriv ℝ k (W ∘ (G.chart a).symm) y‖ ≤ L := by
    intro a k hk y hy
    exact lowRows a k hk y (A.native_window_subset_cutoff c s hs a (subset_closure hy))
  have target : z ∈ (G.chart i).target := (G.regular i).2.2 hz
  have estimates := exitPair_estimates G B m hm cutoff g F W hF hW hh entry hu hu1
    (show 0 < (1 : ℝ) by norm_num) hL (standard.sourceTables G B)
    (standard.exitLowClass G B lowWindow) (G.chart i) (G.maximal i) z target observe
  have hwidth : 0 < width := mul_pos hu (Real.rpow_pos_of_pos hh _)
  have pair_eq : smoothedCorrectionPair B.grade width G.part G.chart G.cutoff W «D» = pair :=
    smoothedCorrectionPair_eq_physical A c s B.grade hwidth W «D»
  have paid : ∀ k ≤ m, width^k * ‖iteratedFDeriv ℝ k
      (chartTensorField (G.chart i) pair.2.val) z‖ ≤ exitGainPrice (n := n) B m L := by
    intro k hk
    have raw := estimates.2.1 k hk
    change width^k * ‖iteratedFDeriv ℝ k (chartTensorField (G.chart i)
      (smoothedCorrectionPair B.grade width G.part G.chart G.cutoff W «D»).2.val) z‖ ≤
        exitGainPrice (n := n) B m L at raw
    rwa [pair_eq] at raw
  have current : ContMDiff IM IY ∞ (installedPosition F W ((s : ℝ)*μ)) :=
    hF.add (contMDiff_const_rescale W hW ((s : ℝ)*μ))
  have inputRegular := incoming_tensor_total_contMDiff g _ current hh.ne' «D»
    (fun x ↦ originalTransferDemand_spec g _ ((s : ℝ)*μ) h hh x)
  have outputRegular := (smoothedCorrectionPair_spec B.grade ((s : ℝ)*width)
    A.part A.chart A.smoothChart A.subordinate A.cutoff A.smoothCutoff A.compactCutoff
    A.supportCutoff W hW «D» inputRegular).2.2.2
  have chartRegular := (chartTensorField_contDiffOn (G.chart i) (G.maximal i)
    pair.2.val outputRegular).contDiffAt ((G.chart i).open_target.mem_nhds target)
  intro k hk
  change width^k * ‖iteratedFDeriv ℝ k
    (fun y ↦ chartComparisonDemand h (G.chart i) pair.2 y) z‖ ≤ h * exitGainPrice (n := n) B m L
  rw [chartComparisonDemand_jet_norm h hh.le pair.2 (G.chart i) z k
    (chartRegular.of_le (by simp))]
  calc
    _ = h * (width^k * ‖iteratedFDeriv ℝ k (chartTensorField (G.chart i) pair.2.val) z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paid k hk) hh.le

#print axioms chartComparisonDemand_native_original_eq
#print axioms physicalNativeDemand_pair_units
#print axioms nativeComparisonDemand_high_jets

end CriticalEmbedding.Convergence
end
