import CriticalEmbedding.Endpoint.FeedbackSourceEndpoint
import CriticalEmbedding.Endpoint.PulseWaveformSource
import CriticalEmbedding.Endpoint.UniformWaveform
import CriticalEmbedding.Convergence.PhysicalFeedbackReferenceJets
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# The extra feedback derivative on the same installed map

An integer return of order N uses derivatives of the normalized shape
row through N. That row contains two derivatives of the physical map.
The performed pulse, terminal and strong waveforms are consequently
priced at J=N+1, and the initial graph is priced through N+2.

The unweighted position estimates already obtained from the actual
waveforms pay the stronger Hessian quarters at every width at most one.
They also pay the original source quarters. Both uses retain the same
first amplitude, width, slopes and terminal map. Only the future caps
in the source preparation can change after this installation.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1
open Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket

universe u v

variable {n a : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "Scale" => {r : ℝ // 0 < r}
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "MetricData" => Reference.Draft.Metric n M

@[reducible] private local instance (priority := 2500) feedbackHessianRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 120000

/-- Read the divided raw Hessian of the final reference on its original
native chart. Its order `k` is position order `k+2` of that same map. -/
theorem TerminalReferenceSlopeJets.divided_rawHessian {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Scale} {F : M → V} {μ price : ℝ} {J : ℕ}
    (paid : TerminalReferenceSlopeJets A c s F μ J price) (hμ : 0 < μ) (smooth : ContMDiff IM IV ∞ F)
    (j : «ι») (z : X) (hz : z ∈ A.observationSet c s j) (k : ℕ) (order : k+1 ≤ J) :
    ‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s F j)) z‖ ≤ price := by
  letI : NormedSpace ℝ (X →L[ℝ] V) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := X) (F := V)
  letI : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] V) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
      (E := X) (F := X →L[ℝ] V)
  let G := nativeReferenceMap A c s F j
  have sg : ContDiffAt ℝ ∞ G z := nativeReferenceMap_smooth A c s F smooth j z hz
  have sh : ContDiffAt ℝ ∞ (ShapeResponse.rawHessian G) z :=
    (sg.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have bound := paid j z hz (k+1) (by omega) order
  change ‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian G) z‖ ≤ price
  rw [iteratedFDeriv_const_smul_apply (sh.of_le (by simp))]
  apply (ContinuousMultilinearMap.opNorm_smul_le (μ⁻¹)
    (iteratedFDeriv ℝ k (ShapeResponse.rawHessian G) z)).trans
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  change μ⁻¹ * ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ G)) z‖ ≤ price
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  calc
    _ ≤ μ⁻¹*(μ*price) := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hμ.le)
    _ = price := by rw [← mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul]

/-- The terminal reference is smooth throughout the target of its native chart. -/
theorem nativeReferenceMap_contDiffOn_target (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : Scale) (F : M → V) (smooth : ContMDiff IM IV ∞ F) (j : «ι») :
    ContDiffOn ℝ ∞ (nativeReferenceMap A c s F j) (A.nativeCharts c s j).target := by
  intro z hz
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart j) (c j) s) hz
  have regular : ContDiffAt ℝ ∞ (F ∘ ((A.nativeCharts c s j).symm : X → M)) z :=
    (smooth.contMDiffAt.comp z coordinate).contDiffAt
  exact (regular.const_smul ((s : ℝ)⁻¹)).contDiffWithinAt

/-- Keep the open native target for differentiation and charge the divided
Hessian to the installed slope table on precisely its observations. -/
theorem PerformedWaveformSource.divided_rawHessian_target_jet {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Scale} {F P : ℕ → M → V} {m J N : ℕ} {μ h price : ℝ}
    (source : PerformedWaveformSource A F P m J s μ h)
    (smooth : ContMDiff IM IV ∞ (F m))
    (paid : TerminalReferenceSlopeJets A c s (F m) μ J price) (nonneg : 0 ≤ price)
    (order : N+1 ≤ J) (j : «ι») (ell : Scale) (unit : (ell : ℝ) ≤ 1) :
    A.observationSet c s j ⊆ (A.nativeCharts c s j).target ∧
      ForcingJet N ell (A.nativeCharts c s j).target (A.observationSet c s j)
        (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s (F m) j)) price := by
  let G := nativeReferenceMap A c s (F m) j
  have sg : ContDiffOn ℝ ∞ G (A.nativeCharts c s j).target :=
    nativeReferenceMap_contDiffOn_target A c s (F m) smooth j
  have sh : ContDiffOn ℝ ∞ (μ⁻¹ • ShapeResponse.rawHessian G) (A.nativeCharts c s j).target := by
    intro z hz
    have regular := sg.contDiffAt ((A.nativeCharts c s j).open_target.mem_nhds hz)
    have raw : ContDiffAt ℝ ∞ (ShapeResponse.rawHessian G) z :=
      (regular.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
    exact (raw.const_smul μ⁻¹).contDiffWithinAt
  constructor
  · intro z hz
    exact nativeOuterCutoff_support_in_chart (A.supportCutoff j) (c j) s hz
  refine ⟨sh,sh.of_le (by simp),nonneg,?_⟩
  intro k hk z hz
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ell.property.le unit)).trans
    (paid.divided_rawHessian source.amplitude_pos smooth j z hz k (by omega))

/-- Restrict the smoothness domain of the installed jet to the observations. -/
theorem PerformedWaveformSource.divided_rawHessian_jet {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Scale} {F P : ℕ → M → V} {m J N : ℕ} {μ h price : ℝ}
    (source : PerformedWaveformSource A F P m J s μ h)
    (smooth : ContMDiff IM IV ∞ (F m))
    (paid : TerminalReferenceSlopeJets A c s (F m) μ J price) (nonneg : 0 ≤ price)
    (order : N+1 ≤ J) (j : «ι») (ell : Scale) (unit : (ell : ℝ) ≤ 1) :
    let O := A.observationSet c s j
    ForcingJet N ell O O (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s (F m) j)) price := by
  obtain ⟨inside,jet⟩ := source.divided_rawHessian_target_jet smooth paid nonneg order j ell unit
  exact ⟨jet.smooth.mono inside,jet.budget.1.mono inside,jet.budget.2⟩

/-- The original partition plateau gives an observed native ball around
every point of its support. Its radius is fixed by the atlas, before the
terminal map or the installation slope is chosen. -/
theorem native_partition_ball_observed (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (j : «ι») (x : M)
    (live : x ∈ tsupport (A.part j)) :
    Metric.ball (A.nativeCharts c s j x) (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius ⊆
      A.observationSet c s j := by
  let B := TransferAtlas.ofBufferedScalarAtlas A c s hs
  intro y hy
  have one : B.cutoff j y = 1 := B.plateau j x live hy
  exact subset_tsupport _ (one.trans_ne one_ne_zero)

/-- Both ends of a local Taylor segment may move inside the same original
partition ball. Every intermediate point remains an actual observation. -/
theorem native_partition_segment_observed (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (j : «ι») (x : M)
    (live : x ∈ tsupport (A.part j)) (y z : X)
    (hy : y ∈ Metric.ball (A.nativeCharts c s j x) (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius)
    (hz : z ∈ Metric.ball (A.nativeCharts c s j x) (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius) :
    segment ℝ y z ⊆ A.observationSet c s j :=
  ((convex_ball _ _).segment_subset hy hz).trans (native_partition_ball_observed A c s hs j x live)

/-- The paid divided Hessian has an open observation domain of the atlas's
preselected radius at a live partition point, with no increase in price. -/
theorem PerformedWaveformSource.divided_rawHessian_partition_jet {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Scale} {F P : ℕ → M → V} {m J N : ℕ} {μ h price : ℝ}
    (source : PerformedWaveformSource A F P m J s μ h)
    (smooth : ContMDiff IM IV ∞ (F m))
    (paid : TerminalReferenceSlopeJets A c s (F m) μ J price) (nonneg : 0 ≤ price)
    (order : N+1 ≤ J) (hs : (s : ℝ) ≤ 1) (j : «ι») (x : M) (live : x ∈ tsupport (A.part j))
    (ell : Scale) (unit : (ell : ℝ) ≤ 1) :
    let U := Metric.ball (A.nativeCharts c s j x) (TransferAtlas.ofBufferedScalarAtlas A c s hs).radius
    IsOpen U ∧ ForcingJet N ell U U
      (μ⁻¹ • ShapeResponse.rawHessian (nativeReferenceMap A c s (F m) j)) price := by
  intro U
  obtain ⟨inside,jet⟩ := source.divided_rawHessian_target_jet smooth paid nonneg order j ell unit
  have observed : U ⊆ A.observationSet c s j := native_partition_ball_observed A c s hs j x live
  have target : U ⊆ (A.nativeCharts c s j).target := observed.trans inside
  refine ⟨Metric.isOpen_ball,jet.smooth.mono target,jet.budget.1.mono target,jet.budget.2.1,?_⟩
  intro k hk y hy
  exact jet.budget.2.2 k hk y (observed hy)

/-- The change of the full tangent map between two receivers costs their
separation times the terminal price, after division by the actual slope. -/
theorem TerminalReferenceSlopeJets.divided_tangent_sub_le {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : Scale} {F : M → V} {μ price : ℝ} {J : ℕ}
    (paid : TerminalReferenceSlopeJets A c s F μ J price) (hμ : 0 < μ) (smooth : ContMDiff IM IV ∞ F)
    (order : 1 ≤ J) (j : «ι») (x y : X) (inside : segment ℝ x y ⊆ A.observationSet c s j) :
    let G := nativeReferenceMap A c s F j
    ‖μ⁻¹ • (fderiv ℝ G y - fderiv ℝ G x)‖ ≤ price*‖y-x‖ := by
  intro G
  have diff (z : X) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ (fderiv ℝ G) z := by
    have sg : ContDiffAt ℝ ∞ G z := nativeReferenceMap_smooth A c s F smooth j z (inside hz)
    exact (sg.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have bound (z : X) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ (fun w ↦ μ⁻¹ • fderiv ℝ G w) z‖ ≤ price := by
    rw [fderiv_fun_const_smul (diff z hz)]
    simpa only [norm_iteratedFDeriv_zero,ShapeResponse.rawHessian,Pi.smul_apply] using
      paid.divided_rawHessian hμ smooth j z (inside hz) 0 order
  rw [smul_sub]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (diff z hz).const_smul μ⁻¹) bound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

#print axioms TerminalReferenceSlopeJets.divided_rawHessian
#print axioms nativeReferenceMap_contDiffOn_target
#print axioms PerformedWaveformSource.divided_rawHessian_target_jet
#print axioms PerformedWaveformSource.divided_rawHessian_jet
#print axioms native_partition_ball_observed
#print axioms native_partition_segment_observed
#print axioms PerformedWaveformSource.divided_rawHessian_partition_jet
#print axioms TerminalReferenceSlopeJets.divided_tangent_sub_le

/-- The same positive position table pays the first array and the
additional Hessian derivative. No comparison between different
installations or between unrelated source fields occurs here. -/
theorem feedback_quarters_of_position_rows (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (P : ℕ → M → V) (slope : ℕ → ℝ) (m N : ℕ)
    (rows : ∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ N+1,
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i))
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    FeedbackStageJetQuarters A c s P slope m N w := by
  intro i hi b z hz l hl hN
  have order : l-1+1 = l := by omega
  have raw := rows i hi b z hz (l-1) (by omega)
  rw [order] at raw
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw hw1)).trans raw

/-- The original source quote is a weaker use of that identical table.
The permitted order need not be at least two; the corresponding range
of requested positive derivatives can be empty. -/
theorem source_quarters_of_position_rows (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : Scale) (P : ℕ → M → V) (slope : ℕ → ℝ) (m N : ℕ)
    (rows : ∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ N+1,
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i))
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k, 2 ≤ k → k ≤ N →
      w^(k-1)*‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i) := by
  intro i hi b z hz k hk hN
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hw hw1)).trans
    (rows i hi b z hz k (by omega))

/-- A numerical cap is read before invoking the actual installation.
It is the endpoint's attained first amplitude, including its joint cap,
and not the external analytic allowance at index zero. -/
theorem installed_feedback_width_unit (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    0 < h ∧ h ≤ 1/2 ∧ 0 ≤ h^(B.block 0).ε ∧ h^(B.block 0).ε ≤ 1 := by
  intro h
  have cap : ∀ r, 0 < finiteExitCap A B initial ρ hρ r := fun r ↦
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
  have paid := physicalInitialAmplitude_spec A B.block (finiteExitCap A B initial ρ hρ) ρ hρ cap
  refine ⟨paid.1,paid.2.1,Real.rpow_nonneg paid.1.le _,?_⟩
  exact Real.rpow_le_one paid.1.le (paid.2.1.trans (by norm_num)) (B.block 0).ε_pos.le

/-- The extra source order is installed once. The result simultaneously
controls the reference first array and raw Hessian at every amplitude
below that same h₀ and every allowed incoming width. -/
theorem installed_feedback_reference_of_position_rows (A : BufferedScalarAtlas «ι» n M)
    (B : PhysicalTransferBlocks A) (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r)
    (ρ : ℝ) (hρ : 0 < ρ) (c : «ι» → X) (s : Scale)
    (F P : ℕ → M → V) (slope : ℕ → ℝ) (m N : ℕ)
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (raw : ContMDiff IM IV ∞ (F 0)) (smooth : ∀ i < m, ContMDiff IM IV ∞ (P i))
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (graph : NativeSourcePositiveJets A (F 0) μ (installedQuarticAmplitude A B initial ρ hρ) (N+2) s)
    (low : NativeReferenceSecondThird A c s (1/2) (F m))
    (rows : ∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ N+1,
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    FeedbackReferenceTables A c s (F m) (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε N := by
  let cap := finiteExitCap A B initial ρ hρ
  have hp : ∀ r, 0 < cap r := fun r ↦
    (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial positive ρ hρ r).1
  have width := installed_feedback_width_unit A B initial positive ρ hρ
  have quarters := feedback_quarters_of_position_rows A c s P slope m N rows
    ((installedQuarticAmplitude A B initial ρ hρ)^(B.block 0).ε) width.2.2.1 width.2.2.2
  exact FeedbackStageJetQuarters.installed_tables A c s B.block cap hp ρ hρ F P slope m N
    step raw smooth μ hμ hμ1 graph low quarters

/-- Every actual state already carries positive amplitude and a width
at most one. The fixed reference table is consequently available on
that very state without another choice of scale. -/
theorem feedback_reference_on_state {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Scale}
    {F : M → V} {h ε : ℝ} {N : ℕ}
    (paid : FeedbackReferenceTables A c s F h ε N) (p : State) (small : p.amplitude ≤ h) :
    ∀ b, ∀ z ∈ A.observationSet c s b, ∀ j ≤ N,
      (2 ≤ j → (p.width*p.amplitude^ε)^(j-1)*
        ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F b)) z‖ ≤ 1/2) ∧
      (p.width*p.amplitude^ε)^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart b).symm : X → M)) (c b) s)) z‖ ≤ 1/2 :=
  paid p.amplitude p.width p.positive small p.width_pos p.width_le_one

/-- Intersecting future analytic caps preserves the reference estimate
because the attained initial amplitude is unchanged. -/
theorem feedback_reference_preserved_at_initial {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {c : «ι» → X} {s : Scale} {F : M → V}
    {initial analytic : ℕ → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {N : ℕ}
    (same : installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ)
    (paid : FeedbackReferenceTables A c s F (installedQuarticAmplitude A B initial ρ hρ) (B.block 0).ε N) :
    FeedbackReferenceTables A c s F (installedQuarticAmplitude A B analytic ρ hρ) (B.block 0).ε N := by
  rw [same]
  exact paid

section Preparation

variable [CompactSpace M] [T2Space M]

/-- Supply the ordinary order quote and the stronger raw Hessian table
from the same performed path. The continuation still requires the
actual finite component solver; this result provides its reference
geometry and full order source at the installed map. -/
theorem feedback_source_preparation_with_hessian {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ} {g auxiliary : MetricData}
    {R : V →L[ℝ] E a} {cb db reserve L α firstCap ρ : ℝ} {hρ : 0 < ρ}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial β : ℕ → ℝ} {LW αW : ℝ}
    (useSeries : WaveformRecordedEvaluator A B g auxiliary R (cb/2) (db/2) reserve K fee)
    (within : ρ ≤ reserve) (quoteSource : FeedbackFiniteSourceQuote A B orders g L α firstCap ρ hρ)
    (positive : ∀ r, 0 < initial r) (firstSmall : initial 0 ≤ firstCap)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (F P : ℕ → M → V) (m : ℕ) (slope : ℕ → ℝ) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (raw : ContMDiff IM IV ∞ (F 0))
    (smooth : ∀ i < m, ContMDiff IM IV ∞ (P i))
    (step : ∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i)
    (height : WaveformInstalledHeight auxiliary R F P m s slope μ cb db)
    (entered : WaveformWeightEntrance A B g (F m) μ c s hs initial positive ρ hρ LW αW)
    (low : NativeReferenceSecondThird A c s (1/2) (F m))
    (graph : NativeSourcePositiveJets A (F 0) μ (installedQuarticAmplitude A B initial ρ hρ) (orders 0+2) s)
    (rows : ∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ orders 0+1,
      ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
        referenceJetStageQuarter m (slope i)) :
    FeedbackSourcePreparation A B orders g (F m) μ c s hs K fee initial β positive ρ hρ L α ∧
    FeedbackReferenceTables A c s (F m) (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε (orders 0) := by
  have width := installed_feedback_width_unit A B initial positive ρ hρ
  have sourceRows := source_quarters_of_position_rows A c s P slope m (orders 0) rows
    ((installedQuarticAmplitude A B initial ρ hρ)^(B.block 0).ε) width.2.2.1 width.2.2.2
  have lower : NativeSourcePositiveJets A (F 0) μ (installedQuarticAmplitude A B initial ρ hρ)
      (orders 0+1) s := fun b d r hr z hz k hk hN ↦ graph b d r hr z hz k hk (by omega)
  exact ⟨feedback_source_preparation_of_installation useSeries within quoteSource positive firstSmall hβ₀ hβ
    F P m slope c s hs μ hμ hμ1 raw smooth step height entered low lower sourceRows,
    installed_feedback_reference_of_position_rows A B initial positive ρ hρ c s F P slope m (orders 0)
      step raw smooth μ hμ hμ1 graph low rows⟩

end Preparation

section MixedWaveforms

variable [CompactSpace M] [T2Space M]
variable {Ord Res Ax Mode Site Reg Labels Harm Channel Leaves Pulses : Type*}
  [Fintype Reg] [Fintype Labels] [Fintype Leaves] [Fintype Pulses]
variable {W : CriticalEmbedding.E n → Type*}
  [∀ x : CriticalEmbedding.E n, NormedAddCommGroup (W x)]
  [∀ x : CriticalEmbedding.E n, InnerProductSpace ℝ (W x)]
  [∀ x : CriticalEmbedding.E n, CompleteSpace (W x)]

/-- Actual pulse, terminal and strong observations use one prepaid
order N+1. The cap is then selected after the finite ratios, but before
the amplitude, raw graph and maps of the performed installation.
Every reference conclusion belongs to F m at the original h₀. -/
theorem exists_mixed_feedback_reference_source {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    (auxiliary : MetricData)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (initial : ℕ → ℝ) (positive : ∀ r, 0 < initial r) (ρ : ℝ) (hρ : 0 < ρ)
    (R : V →L[ℝ] E a) (cb db : ℝ) (hcb : 0 < cb) (hdb : 0 < db)
    (T : Labels → TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) W)
    (data : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n))
    (S : ∀ l, FourPartEntryMaterial (W := W) (T l) (data l))
    (pulse : Pulses → FinitePulseMaterial n)
    (N : ℕ) (hN : 1 ≤ N) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let h := installedQuarticAmplitude A B initial ρ hρ
    ∀ (g : ℕ) (C : ℝ) (hist : Labels → HistoryPrices) (δ : ℝ) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ price : ℝ, 0 < price ∧ ∀ (m : ℕ) (ratio : ℕ → ℝ),
      (∀ i < m, 0 < ratio i ∧ ratio i ≤ 1) → ∀ metricCap : ℝ, 0 < metricCap →
      ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ metricCap ∧ ∀ amplitude : ℝ, 0 < amplitude → amplitude ≤ a₀ →
      ∀ (c : «ι» → X) (s : Scale) (F P : ℕ → M → V) («D» : ℕ → Debit) (slope : ℕ → ℝ) (μ : ℝ),
        (∀ i < m, slope i = amplitude*ratio i) →
        (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
        ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) → 0 < μ → μ ≤ 1 →
        NativeSourcePositiveJets A (F 0) μ h (N+2) s →
        Reference.Draft.heightMargins (R ∘ F 0) distance cb db →
        (∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b,
          AppliedPulseObservation pulse (N+1) F «D» slope i (A.chart b) (c b) s z ∨
          AnchoredTerminalObservation (Donor:=Donor) (Copy:=Copy) T data S hist anchorFee
            g (N+1) C δ amplitude F «D» slope i (A.chart b) (c b) s z ∨
          StrongPositionObservation strong (N+1) (F i) (F (i+1)) (slope i) (A.chart b) (c b) s z) →
        FiniteInstallationNativeSteps A F m (fun _ ↦ ⟨1,zero_lt_one⟩) slope (fun _ ↦ price) ∧
        WaveformInstalledHeight auxiliary R F P m s slope μ cb db ∧
        NativeReferenceSecondThird A c s (1/2) (F m) ∧
        (∀ i < m, ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ N+1,
          ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s b).symm : X → M)) z‖ ≤
            referenceJetStageQuarter m (slope i)) ∧
        FeedbackStageJetQuarters A c s P slope m N (h^(B.block 0).ε) ∧
        FeedbackReferenceTables A c s (F m) h (B.block 0).ε N := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let h := installedQuarticAmplitude A B initial ρ hρ
  dsimp only
  intro g C hist δ anchorFee strong
  have prices := exists_mixed_pulse_waveform_height_source (M:=M) (W:=W)
    (Donor:=Donor) (Copy:=Copy) (Leaves:=Leaves) (Harm:=Harm) (Channel:=Channel)
    auxiliary A R cb db hcb hdb T data S pulse (N+1) (by omega)
  dsimp only at prices
  specialize prices g C hist δ anchorFee strong
  obtain ⟨price,hprice,buy⟩ := prices
  refine ⟨price,hprice,?_⟩
  intro m ratio ratios metricCap positiveCap
  obtain ⟨a₀,ha₀,below,read⟩ := buy m ratio ratios metricCap positiveCap
  refine ⟨a₀,ha₀,below,?_⟩
  intro amplitude positiveAmplitude small c s F P «D» slope μ slopes step raw smooth hμ hμ1 graph height windows
  have seed := installed_feedback_width_unit A B initial positive ρ hρ
  obtain ⟨steps,installed,rows,low⟩ := read amplitude positiveAmplitude small c s F P «D» slope μ h
    slopes step raw smooth hμ hμ1 seed.1.le seed.2.1 graph height windows
  exact ⟨steps,installed,low,rows,
    feedback_quarters_of_position_rows A c s P slope m N rows (h^(B.block 0).ε) seed.2.2.1 seed.2.2.2,
    installed_feedback_reference_of_position_rows A B initial positive ρ hρ c s F P slope m N
      step raw smooth μ hμ hμ1 graph low rows⟩

end MixedWaveforms

section Executed

variable [CompactSpace M] [T2Space M]

/-- The installed stronger reference is read on every repeat of the
first block in the actual recorded run. Later blocks retain their own
finite order source; this assertion does not replace them by the
single finite order of the first block. -/
theorem feedback_reference_on_first_block_run {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {g : MetricData} {F : M → V} {μ : ℝ}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {analytic β : ℕ → ℝ}
    {ρ h : ℝ} {hρ : 0 < ρ} {hp : 0 < h} {hsmall : h < 1} {N : ℕ}
    (paid : FeedbackReferenceTables A c s F h (B.block 0).ε N)
    (run : AttainedLocalRun (finiteExitSystem A c s hs B.block g F ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
      (PhysicalIterationState.first h hp hsmall)) :
    ∀ j, stageIndex run.entry j = 0 → ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ N,
      let p := run.state j
      let width := p.width*p.amplitude^(B.block (stageIndex run.entry j)).ε
      (2 ≤ k → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s F b)) z‖ ≤ 1/2) ∧
      width^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart b).symm : X → M)) (c b) s)) z‖ ≤ 1/2 := by
  intro j first b z hz k hk p width
  have row := feedback_reference_on_state paid p (attained_weight_amplitude_le_initial run j) b z hz k hk
  simpa only [width,first] using row

/-- Extract the actual convergent series from its prepared source and
retain both geometric readings on that same run. The only remaining
analytic input is the finite component solver on reached states. -/
theorem feedback_series_with_first_reference_hessian {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ} {g : MetricData} {F : M → V} {μ : ℝ}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {K fee : ℕ → Fin 4 → ℝ≥0}
    {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r} {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (prepared : FeedbackSourcePreparation A B orders g F μ c s hs K fee initial β positive ρ hρ L α)
    (reference : FeedbackReferenceTables A c s F (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε (orders 0))
    (solve : ∀ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) → analytic 0 = initial 0 →
      EndpointCorrectionOrderReader A B orders c s hs g F μ L α
        (installedQuarticAmplitude A B initial ρ hρ) analytic ρ hρ →
      let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      FeedbackSourceComponentSolves A B orders g F μ c s hs K fee analytic β ρ hρ
        h seed.1 seed.2.1 L α rowPrice) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = h ∧
      ∃ (run : AttainedLocalRun (finiteExitSystem A c s hs B.block g F ((s : ℝ)*μ) β
        (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
        (PhysicalIterationState.first h seed.1 seed.2.1))
        (W : ℕ → Fin 4 → QuarticWeight n M),
        (∀ j, let r := stageIndex run.entry j
          PhysicalCorrectionOrderAt A c s B.block g F μ L α ρ r (orders r) (run.state j) ∧
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r (run.state j) ∧
          PricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) r (β r) (run.state j) (K r) (fee r) (W j)) ∧
        (∀ j, (run.state j).move (run.state (j+1)) =
          (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (run.state j).amplitude)) ∧
        (∀ j, stageIndex run.entry j = 0 → ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ orders 0,
          let p := run.state j
          let width := p.width*p.amplitude^(B.block (stageIndex run.entry j)).ε
          (2 ≤ k → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s F b)) z‖ ≤ 1/2) ∧
          width^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
            (nativePosition (F ∘ ((A.chart b).symm : X → M)) (c b) s)) z‖ ≤ 1/2) ∧
        PrescribedMetricWitness g (fun x ↦ F x + ∑' j, ((s : ℝ)*μ) •
          (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (run.state j).amplitude) x) := by
  intro h seed
  obtain ⟨analytic,rowPrice,positiveCaps,atZero,same,_,_,_,reader,finish⟩ := prepared
  obtain ⟨run,W,paid,moves,witness⟩ := finish (solve analytic rowPrice positiveCaps atZero reader)
  exact ⟨analytic,rowPrice,positiveCaps,atZero,same,run,W,paid,moves,
    feedback_reference_on_first_block_run reference run,witness⟩

/-- Issue the actual analytic cap and its measured rows before accepting the
four priced weights. The first-block Hessian is read on the resulting run. -/
theorem FeedbackPricedSourcePreparation.series_with_first_reference_hessian {A : BufferedScalarAtlas «ι» n M}
    {B : PhysicalTransferBlocks A} {orders : ℕ → ℕ} {g : MetricData} {F : M → V} {μ : ℝ}
    {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1} {K fee : ℕ → Fin 4 → ℝ≥0}
    {initial β : ℕ → ℝ} {positive : ∀ r, 0 < initial r} {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (prepared : FeedbackPricedSourcePreparation A B orders g F μ c s hs K fee initial β positive ρ hρ L α)
    (reference : FeedbackReferenceTables A c s F (installedQuarticAmplitude A B initial ρ hρ)
      (B.block 0).ε (orders 0)) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧ analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
      EndpointReferenceTable A B c s F analytic ρ hρ ∧
      InstalledReferenceRows A B.block c s F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
      EndpointCorrectionOrderReader A B orders c s hs g F μ L α h analytic ρ hρ ∧
      (ReachablePricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) K fee β
        (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
      ∃ (run : AttainedLocalRun (finiteExitSystem A c s hs B.block g F ((s : ℝ)*μ) β
        (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
        (PhysicalIterationState.first h seed.1 seed.2.1))
        (W : ℕ → Fin 4 → QuarticWeight n M),
        (∀ j, let r := stageIndex run.entry j
          PhysicalCorrectionOrderAt A c s B.block g F μ L α ρ r (orders r) (run.state j) ∧
          IncomingReferenceRows A B.block c s F (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r (run.state j) ∧
          PricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) r (β r) (run.state j) (K r) (fee r) (W j)) ∧
        (∀ j, (run.state j).move (run.state (j+1)) =
          (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (run.state j).amplitude)) ∧
        (∀ j, stageIndex run.entry j = 0 → ∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ orders 0,
          let p := run.state j
          let width := p.width*p.amplitude^(B.block (stageIndex run.entry j)).ε
          (2 ≤ k → width^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s F b)) z‖ ≤ 1/2) ∧
          width^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
            (nativePosition (F ∘ ((A.chart b).symm : X → M)) (c b) s)) z‖ ≤ 1/2) ∧
        PrescribedMetricWitness g (fun x ↦ F x + ∑' j, ((s : ℝ)*μ) •
          (QuarticPacketFamily.ofWeights (W j)).displacement (Real.sqrt (run.state j).amplitude) x)) := by
  intro h seed
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,source,rows,reader,finish⟩ := prepared
  refine ⟨analytic,rowPrice,caps,atZero,same,priced,source,rows,reader,?_⟩
  intro supply
  obtain ⟨run,W,paid,moves,witness⟩ := finish supply
  exact ⟨run,W,paid,moves,feedback_reference_on_first_block_run reference run,witness⟩

end Executed

end CriticalEmbedding.Endpoint
end
