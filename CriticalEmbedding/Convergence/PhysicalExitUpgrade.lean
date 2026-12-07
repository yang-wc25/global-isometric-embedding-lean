import CriticalEmbedding.Convergence.PhysicalExitMeasurements
import CriticalEmbedding.Convergence.PhysicalClassPropagation

/-!
# Passing the actual higher test produces the next physical class

The compact test region is the closure of the outer window used by the
Taylor estimates. Smoothness of the chart jets extends each operation's
bounds to that closure. Consequently the scheduler measures precisely the
standardized tensor and position entries needed by the next operation.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) upgradeFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable (A : TransferAtlas n M ι) (b : TransferBlock)

/-- Use the given chart domains and the same buffered windows as the
source tables, including their boundaries for the compact history bound. -/
def TransferAtlas.exitRegion (a : ι) : Set X :=
  closure (atlasTaylorWindow A.part A.chart a A.radius)

theorem TransferAtlas.exitRegion_spec (a : ι) :
    IsCompact (A.exitRegion a) ∧ A.exitRegion a ⊆ (A.chart a).target := by
  obtain ⟨_, _, _, inside, plateau, _, _, _⟩ := atlasTaylorWindow_spec A.part A.chart A.cutoff
    A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  refine ⟨(A.regular a).2.1.of_isClosed_subset isClosed_closure ?_, inside a⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  exact subset_tsupport (A.cutoff a) (ne_of_eq_of_ne (plateau a hz) one_ne_zero)

/-- All chart jets of a smooth ambient displacement have continuous norms
on this closure. Differentiation takes place in the open chart target. -/
private theorem mapJet_continuousOn_exitRegion (a : ι) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : M → Z) (hF : ContMDiff IM 𝓘(ℝ,Z) ∞ F)
    (k : ℕ) (w : ℝ) :
    ContinuousOn (fun z ↦ w * ‖iteratedFDeriv ℝ k (F ∘ (A.chart a).symm) z‖) (A.exitRegion a) := by
  intro z hz
  have smooth : ContDiffAt ℝ ∞ (F ∘ (A.chart a).symm) z :=
    (hF.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas (A.maximal a)
      ((A.exitRegion_spec a).2 hz))).contDiffAt
  have jet : ContinuousAt (iteratedFDeriv ℝ k (F ∘ (A.chart a).symm)) z :=
    (smooth.iteratedFDeriv_right (m := 0) (by simp)).continuousAt
  exact (continuousAt_const.mul jet.norm).continuousWithinAt

private theorem weightedJet_bound_on_exitRegion (a : ι) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : X → Z)
    (hf : ContDiffOn ℝ ∞ f (A.chart a).target) (k : ℕ) (w C : ℝ)
    (h : ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius, w * ‖iteratedFDeriv ℝ k f z‖ ≤ C) :
    ∀ z ∈ A.exitRegion a, w * ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  have reg : ContinuousOn (fun z ↦ w * ‖iteratedFDeriv ℝ k f z‖) (A.exitRegion a) := by
    intro z hz
    have smooth := hf.contDiffAt ((A.chart a).open_target.mem_nhds ((A.exitRegion_spec a).2 hz))
    have jet : ContinuousAt (iteratedFDeriv ℝ k f) z :=
      (smooth.iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact (continuousAt_const.mul jet.norm).continuousWithinAt
  exact fun _ hz ↦ le_on_closure h reg continuousOn_const hz

/-- The C³ part of an operation's low class therefore pays the low rows of
the compact prolongation estimate, even at boundary observation points. -/
theorem ExitLowClass.observationLow {g : MetricData} {Fstar W : M → Y} {μ h L : ℝ}
    (low : ExitLowClass A g Fstar W μ h L) (hW : ContMDiff IM IY ∞ W) :
    ∀ a, ∀ z ∈ A.exitRegion a, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ (k + 1) (W ∘ (A.chart a).symm) z‖ ≤ L := by
  intro a z hz k hk
  have bound (y : X) (hy : y ∈ atlasTaylorWindow A.part A.chart a A.radius) :
      (1 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) (W ∘ (A.chart a).symm) y‖ ≤ L := by
    simpa only [one_mul] using low.position a (k + 1) (by omega) y hy
  simpa only [one_mul] using
    le_on_closure bound (mapJet_continuousOn_exitRegion A a W hW (k + 1) 1) continuousOn_const hz

/-- Both complete finite correction estimates extend to the compact exit
regions. Smoothness of the comparison tensor is derived from the original
demand and the actual atlas smoother. -/
theorem ExitCorrectionAt.on_exitRegion (m : ℕ) (g : MetricData) (Fstar W U : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (hU : ContMDiff IM IY ∞ U)
    {μ h u v : ℝ} (hh : 0 < h)
    (openPrices : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      ExitCorrectionAt A b m g Fstar W U μ h u v (A.chart a) z) :
    ∀ a, ∀ z ∈ A.exitRegion a, ExitCorrectionAt A b m g Fstar W U μ h u v (A.chart a) z := by
  let F := installedPosition Fstar W μ
  let D := originalTransferDemand g F μ h
  let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W D
  let Fs := installedPosition Fstar pair.1 μ
  have hF : ContMDiff IM IY ∞ F := hstar.add (contMDiff_const_rescale W hW μ)
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D
    (fun x ↦ originalTransferDemand_spec g F μ h hh x)
  have spec := smoothedCorrectionPair_spec b.grade (u * h ^ b.ε) A.part A.chart A.maximal
    A.subordinate A.cutoff (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.1)
    (fun i ↦ (A.regular i).2.2) W hW D hD
  have hFs : ContMDiff IM IY ∞ Fs := hstar.add (contMDiff_const_rescale _ spec.2.2.1 μ)
  intro a z hz
  constructor
  · intro k hk
    have tensor := chartTensorField_contDiffOn (A.chart a) (A.maximal a) pair.2.val spec.2.2.2
    have comparison := chartTensorField_comparisonResidual_contDiffOn (A.chart a) (A.maximal a)
      h μ pair.2 tensor Fs U hFs hU
    exact weightedJet_bound_on_exitRegion A a _ comparison k (v ^ k) _
      (fun y hy ↦ (openPrices a y hy).1 k hk) z hz
  · intro k hk
    have op (y : X) (hy : y ∈ atlasTaylorWindow A.part A.chart a A.radius) :=
      (openPrices a y hy).2 k hk
    exact le_on_closure op (mapJet_continuousOn_exitRegion A a U hU (k + 1) (v ^ k)) continuousOn_const hz

/-- The next block's two scalar inequalities are equivalent to the actual
standardized source class on the outer windows of the very same atlas. -/
theorem physicalExitMeasurements_iff_standard (g : MetricData) (Fstar W : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (μ h u : ℝ) (hh : 0 < h) :
    (physicalResidualMeasurement A A.exitRegion b.grade g Fstar W μ h u ≤ 1 ∧
      physicalPositionMeasurement A A.exitRegion b.grade W u ≤ 1) ↔
      StandardPhysicalClass A b g Fstar W μ h u := by
  let F := installedPosition Fstar W μ
  let D := originalTransferDemand g F μ h
  have hF : ContMDiff IM IY ∞ F := hstar.add (contMDiff_const_rescale W hW μ)
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D
    (fun x ↦ originalTransferDemand_spec g F μ h hh x)
  rw [physicalExitMeasurements_pass_iff A A.exitRegion (fun a ↦ (A.exitRegion_spec a).1)
    (fun a ↦ (A.exitRegion_spec a).2) b.grade g Fstar W hstar hW μ h u hh]
  constructor
  · rintro ⟨tensor, position⟩
    exact ⟨fun a z hz k hk ↦ tensor a z (subset_closure hz) k hk,
      fun a z hz i hi hm ↦ position a z (subset_closure hz) i hi hm⟩
  · intro standard
    constructor
    · intro a z hz k hk
      have smooth := chartTensorField_contDiffOn (A.chart a) (A.maximal a) D.val hD
      exact weightedJet_bound_on_exitRegion A a _ smooth k (u ^ k) 1
        (fun y hy ↦ standard.tensor a y hy k hk) z hz
    · intro a z hz i hi him
      have op (y : X) (hy : y ∈ atlasTaylorWindow A.part A.chart a A.radius) :=
        standard.position a y hy i hi him
      exact le_on_closure op (mapJet_continuousOn_exitRegion A a W hW (3 + i) (u ^ i)) continuousOn_const hz

/-- Any compact observation regions covering the outer Taylor windows give
the forward upgrade needed by the scheduler. In particular they may be the
larger cutoff supports already used to measure the physical C³ reserve. -/
theorem standardPhysicalClass_of_measurements (T : ι → Set X) (hT : ∀ a, IsCompact (T a))
    (hTe : ∀ a, T a ⊆ (A.chart a).target)
    (covers : ∀ a, atlasTaylorWindow A.part A.chart a A.radius ⊆ T a)
    (g : MetricData) (Fstar W : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (hW : ContMDiff IM IY ∞ W) (μ h u : ℝ) (hh : 0 < h)
    (tensor : physicalResidualMeasurement A T b.grade g Fstar W μ h u ≤ 1)
    (position : physicalPositionMeasurement A T b.grade W u ≤ 1) :
    StandardPhysicalClass A b g Fstar W μ h u := by
  obtain ⟨r, p⟩ := (physicalExitMeasurements_pass_iff A T hT hTe b.grade g Fstar W hstar hW
    μ h u hh).mp ⟨tensor, position⟩
  exact ⟨fun a z hz k hk ↦ r a z (covers a hz) k hk,
    fun a z hz i hi him ↦ p a z (covers a hz) i hi him⟩

/-- On every outer Taylor window the cutoff equals one, so its entire
closure lies in the compact cutoff support used by the low-position norm. -/
theorem TransferAtlas.exitRegion_subset_cutoff (a : ι) :
    A.exitRegion a ⊆ tsupport (A.cutoff a) := by
  obtain ⟨_, _, _, _, plateau, _, _, _⟩ := atlasTaylorWindow_spec A.part A.chart A.cutoff
    A.radius_pos (fun i ↦ (A.regular i).2.2) A.plateau
  apply closure_minimal _ (isClosed_tsupport _)
  exact fun z hz ↦ subset_tsupport (A.cutoff a) (ne_of_eq_of_ne (plateau a hz) one_ne_zero)

/-- The compact cutoff support is itself a concrete admissible testing
region. The source class still uses its fixed outer Taylor windows. -/
theorem standardPhysicalClass_of_cutoff_measurements (g : MetricData) (Fstar W : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (μ h u : ℝ) (hh : 0 < h)
    (tensor : physicalResidualMeasurement A (fun a ↦ tsupport (A.cutoff a)) b.grade
      g Fstar W μ h u ≤ 1)
    (position : physicalPositionMeasurement A (fun a ↦ tsupport (A.cutoff a)) b.grade W u ≤ 1) :
    StandardPhysicalClass A b g Fstar W μ h u := by
  exact standardPhysicalClass_of_measurements A b (fun a ↦ tsupport (A.cutoff a))
    (fun a ↦ (A.regular a).2.1) (fun a ↦ (A.regular a).2.2)
    (fun a ↦ subset_closure.trans (A.exitRegion_subset_cutoff a)) g Fstar W hstar hW μ h u hh
    tensor position

/-- The order-zero entry of the incoming tensor class pays the low demand
norm. Only the separately protected C³ position entries are needed here. -/
theorem StandardPhysicalClass.exitLowClass {g : MetricData} {Fstar W : M → Y} {μ h u L : ℝ}
    (standard : StandardPhysicalClass A b g Fstar W μ h u)
    (positionLow : ∀ a, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      ‖iteratedFDeriv ℝ k (W ∘ (A.chart a).symm) z‖ ≤ L) :
    ExitLowClass A g Fstar W μ h L := by
  refine ⟨?_, positionLow⟩
  intro a z hz
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using standard.tensor a z hz 0 (Nat.zero_le _)

/-- The genuine standardized incoming class and the two open-window
operation estimates furnish all the analytic fields of the compact-trace
producer. Its closed-window velocity bound for earlier corrections is a
consequence of the same comparison/speed pair. -/
theorem PhysicalExitOperation.of_standard (r m : ℕ) (g : MetricData) (Fstar : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) {μ β L : ℝ} (W : S → M → Y) (U : S → S → M → Y)
    (amp width : S → ℝ) (x y : S) (hx : 0 < amp x)
    (hW : ContMDiff IM IY ∞ (W x)) (hU : ContMDiff IM IY ∞ (U x y))
    (step : W y = W x + U x y) (amplitude : amp y = amp x ^ (65 / 32 : ℝ))
    (outgoing : width y = amp x ^ (blockExponent r + 2 * β))
    (standard : StandardPhysicalClass A b g Fstar (W x) μ (amp x) (width x))
    (positionLow : ∀ a, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      ‖iteratedFDeriv ℝ k (W x ∘ (A.chart a).symm) z‖ ≤ L)
    (chart : ∀ a, ∀ z ∈ A.exitRegion a, ExitObservation A b m (A.chart a) z)
    (joint : ∀ a, ∀ z ∈ atlasTaylorWindow A.part A.chart a A.radius,
      ExitCorrectionAt A b m g Fstar (W x) (U x y) μ (amp x) (width x) (width y) (A.chart a) z) :
    PhysicalExitOperation A b A.exitRegion r m g Fstar μ β L W U amp width x y := by
  have low := standard.exitLowClass A b positionLow
  exact ⟨step, hU, amplitude, outgoing, standard.sourceTables A b, low,
    low.observationLow A hW, chart,
    ExitCorrectionAt.on_exitRegion A b m g Fstar (W x) (U x y) hstar hW hU hx joint⟩

/-- The two numerical pass inequalities upgrade this actual attained state.
The scale and smoothness after the operation follow from its recurrence. -/
theorem PhysicalExitOperation.upgrade (next : TransferBlock) (r : ℕ)
    (g : MetricData) (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    {μ β L : ℝ} {W : S → M → Y} {U : S → S → M → Y} {amp width : S → ℝ} {x y : S}
    (step : PhysicalExitOperation A b A.exitRegion r next.grade g Fstar μ β L W U amp width x y)
    (hx : 0 < amp x) (hW : ContMDiff IM IY ∞ (W x))
    (tensor : physicalResidualMeasurement A A.exitRegion next.grade g Fstar (W y) μ (amp y) (width y) ≤ 1)
    (position : physicalPositionMeasurement A A.exitRegion next.grade (W y) (width y) ≤ 1) :
    StandardPhysicalClass A next g Fstar (W y) μ (amp y) (width y) := by
  have hy : 0 < amp y := by rw [step.amplitude]; exact Real.rpow_pos_of_pos hx _
  have smooth : ContMDiff IM IY ∞ (W y) := by rw [step.install]; exact hW.add step.smooth
  exact (physicalExitMeasurements_iff_standard A next g Fstar (W y) hstar smooth μ
    (amp y) (width y) hy).mp ⟨tensor, position⟩

/-- In the actual scheduler the third test is precisely the next entrance
threshold. The other two are exactly the higher standardized class. -/
theorem passesNextPhysicalGrade_iff (next : TransferBlock) (g : MetricData) (Fstar : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (W : S → M → Y) (amp width : S → ℝ)
    (threshold : ℝ) (y : S) (hW : ContMDiff IM IY ∞ (W y)) (hy : 0 < amp y) :
    passesNextGrade
      (fun s ↦ physicalResidualMeasurement A A.exitRegion next.grade g Fstar (W s) μ (amp s) (width s))
      (fun s ↦ physicalPositionMeasurement A A.exitRegion next.grade (W s) (width s))
      amp threshold y ↔ StandardPhysicalClass A next g Fstar (W y) μ (amp y) (width y) ∧ amp y ≤ threshold := by
  have eq := physicalExitMeasurements_iff_standard A next g Fstar (W y) hstar hW μ (amp y) (width y) hy
  constructor
  · rintro ⟨r, p, t⟩
    exact ⟨eq.mp ⟨r, p⟩, t⟩
  · rintro ⟨std, t⟩
    exact ⟨(eq.mpr std).1, (eq.mpr std).2, t⟩

#print axioms TransferAtlas.exitRegion_spec
#print axioms physicalExitMeasurements_iff_standard
#print axioms standardPhysicalClass_of_cutoff_measurements
#print axioms PhysicalExitOperation.of_standard
#print axioms PhysicalExitOperation.upgrade
#print axioms passesNextPhysicalGrade_iff

end CriticalEmbedding.Convergence
