import CriticalEmbedding.Convergence.Smoothing.CoupledMoments
import CriticalEmbedding.Endpoint.NativeSeriesEndpoint

/-!
# Transfer from a smoothed comparison to the actual physical series

Manuscript lines 3518–3578 and 3664–3715. The two operands of the smoother
are the accumulated position and the original metric deficit at that position.
The finite correction supplies its velocity and its comparison error on the
same displacement. The Taylor estimates for the two smoothing discrepancies
are generated here from the incoming tables in the buffered atlas.

Each block receives a price and an entry threshold before its input maps are
chosen. The threshold absorbs that price after division by the next amplitude.
The resulting bounds apply in every incoming tensor order, including order zero
on the one fixed physical observation chart needed at each point in the limit.
The finite partial sums and the resulting pointwise series coincide with the
positions and displacements used by the endpoint.
-/

noncomputable section

open Filter Manifold Bundle Set MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence

open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) transferFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The same finite material atlas, partition and outer cutoffs at every operation. -/
structure TransferAtlas (n : ℕ) (M ι : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] where
  chart : ι → OpenPartialHomeomorph M (E n)
  maximal : ∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M
  part : SmoothPartitionOfUnity ι 𝓘(ℝ, E n) M univ
  subordinate : part.IsSubordinate (fun i ↦ (chart i).source)
  cutoff : ι → E n → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  regular : ∀ i, ContDiff ℝ ∞ (cutoff i) ∧ HasCompactSupport (cutoff i) ∧
    tsupport (cutoff i) ⊆ (chart i).target
  plateau : ∀ i, ∀ x ∈ tsupport (part i), EqOn (cutoff i) (fun _ ↦ 1)
    (Metric.ball (chart i x) radius)

/-- A supplied finite open material cover on a compact manifold gives these
atlas data with one common positive buffer radius. -/
theorem exists_transferAtlas [CompactSpace M] [T2Space M]
    (chart : ι → OpenPartialHomeomorph M X)
    (he : ∀ i, chart i ∈ IsManifold.maximalAtlas IM ∞ M)
    (cover : ι → Set M) (hc : ∀ i, IsOpen (cover i)) (hall : univ ⊆ ⋃ i, cover i)
    (hsub : ∀ i, cover i ⊆ (chart i).source) :
    ∃ A : TransferAtlas n M ι, A.chart = chart ∧ A.part.IsSubordinate cover := by
  obtain ⟨part, θ, ρ, hp, hρ, hθ⟩ := exists_finite_chart_buffers chart cover hc hall hsub
  exact ⟨⟨chart, he, part, fun i ↦ (hp i).trans (hsub i), θ, ρ, hρ,
    fun i ↦ ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1⟩,
    fun i ↦ (hθ i).2.2.2.2⟩, rfl, hp⟩

/-- Fixed inputs to the block price. The two original standardized tables
have bound one. The last two prices belong to the finite correction lemma. -/
structure TransferBlock where
  grade : ℕ
  overlap : ℕ
  ε : ℝ
  ε_pos : 0 < ε
  grade_slack : 4.88 ≤ ε * (grade : ℝ)
  partitionPrice : ℝ≥0
  transitionPrice : ℝ≥0
  comparisonPrice : ℝ≥0
  velocityPrice : ℝ≥0

/-- The physical position used in the residual, with the fixed scale paid
once. `W` and each correction are expressed in the same ambient units. -/
def installedPosition (Fstar W : M → Y) (μ : ℝ) : M → Y := Fstar + μ • W

/-- The input tensor is determined by the independently prescribed metric
and the actual map. Its symmetry follows from the two inner products. -/
def originalTransferDemand (g : MetricData) (F : M → Y) (μ h : ℝ) :
    SymmetricTensorSection (I := IM) (M := M) := by
  refine ⟨fun x ↦ h⁻¹ • ((μ ^ 2)⁻¹ • originalResidual g F x), fun x ↦ ⟨?_⟩⟩
  intro v w
  change h⁻¹ * ((μ ^ 2)⁻¹ * (g.inner x v w - inner ℝ (mvfderiv IM F x v) (mvfderiv IM F x w))) =
    h⁻¹ * ((μ ^ 2)⁻¹ * (g.inner x w v - inner ℝ (mvfderiv IM F x w) (mvfderiv IM F x v)))
  rw [g.symm x v w, real_inner_comm (mvfderiv IM F x v) (mvfderiv IM F x w)]

theorem originalTransferDemand_spec (g : MetricData) (F : M → Y) (μ h : ℝ) (hh : 0 < h)
    (x : M) : (μ ^ 2)⁻¹ • originalResidual g F x = h • (originalTransferDemand g F μ h).val x := by
  change _ = h • (h⁻¹ • _)
  rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

variable (A : TransferAtlas n M ι) (b : TransferBlock)

/-- Incoming top-order bounds on the buffered source charts used by the
Taylor remainders. The derivative of the position costs three extra orders. -/
structure TransferSourceTables (g : MetricData) (Fstar W : M → Y) (μ h u : ℝ) : Prop where
  tensor : ∀ i, ∀ z ∈ atlasTaylorWindow A.part A.chart i A.radius,
    u ^ b.grade * ‖iteratedFDeriv ℝ b.grade (chartTensorField (A.chart i)
      (originalTransferDemand g (installedPosition Fstar W μ) μ h).val) z‖ ≤ 1
  position : ∀ i, ∀ z ∈ atlasTaylorWindow A.part A.chart i A.radius,
    u ^ b.grade * ‖iteratedFDeriv ℝ (b.grade + 3) (W ∘ (A.chart i).symm) z‖ ≤ 1

/-- Prices of the active chart changes and partition derivatives at an
observation point. No derivative of a residual appears in this table. -/
structure TransferObservation (e : OpenPartialHomeomorph M X) (z : X) : Prop where
  overlap : (A.part.fintsupport (e.symm z)).card ≤ b.overlap
  partition : ∀ i ∈ A.part.fintsupport (e.symm z), ∀ a ≤ b.grade + 1,
    ‖iteratedFDeriv ℝ a ((A.part i) ∘ e.symm) z‖ ≤ b.partitionPrice
  transition : ∀ i ∈ A.part.fintsupport (e.symm z), ∀ a, 1 ≤ a → a ≤ b.grade + 1 →
    ‖iteratedFDeriv ℝ a ((A.chart i) ∘ e.symm) z‖ ≤ (b.transitionPrice : ℝ) ^ a

/-- The exact two estimates requested of one realized finite correction.
The comparison uses the pair smoothed at the operation's own width. -/
def TransferCorrectionAt (g : MetricData) (Fstar W V : M → Y) (μ h u v : ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) : Prop :=
  let D := originalTransferDemand g (installedPosition Fstar W μ) μ h
  let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W D
  (∀ k ≤ b.grade, v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
    (comparisonResidual (I := IM) h μ pair.2 (installedPosition Fstar pair.1 μ) V)) z‖ ≤
      (b.comparisonPrice : ℝ) * h ^ (2 + 1 / 8 : ℝ)) ∧
  ∀ k ≤ b.grade, v ^ k * ‖iteratedFDeriv ℝ (k + 1) (V ∘ (e.symm : X → M)) z‖ ≤
    (b.velocityPrice : ℝ) * h ^ (2 / 5 : ℝ)

/-- One explicit Taylor remainder price shared by the tensor and displacement.
The atlas argument is retained for the public interface; only the elected
numerical geometry prices enter its value. -/
def transferMomentPrice (_A : TransferAtlas n M ι) (b : TransferBlock) : ℝ :=
  uniformMomentCost b.grade b.overlap b.partitionPrice b.transitionPrice 1 1

theorem transferMomentPrice_pos : 0 < transferMomentPrice A b :=
  uniformMomentCost_pos b.grade b.overlap b.partitionPrice.property b.transitionPrice.property
    zero_le_one zero_le_one

theorem transferMomentPrice_atlas_independent (A' : TransferAtlas n M ι) :
    transferMomentPrice A b = transferMomentPrice A' b := rfl

/-- Price of the unsmoothed residual, including its complete mixed term. -/
def unsmoothedTransferPrice : ℝ := transferMomentPrice A b + (b.comparisonPrice : ℝ) +
  2 * (2 : ℝ) ^ b.grade * transferMomentPrice A b * (b.velocityPrice : ℝ)

private theorem transferPrice_pos : 0 < unsmoothedTransferPrice A b := by
  have hC : 0 < transferMomentPrice A b := transferMomentPrice_pos A b
  have hR : 0 ≤ (b.comparisonPrice : ℝ) := b.comparisonPrice.property
  have hV : 0 ≤ (b.velocityPrice : ℝ) := b.velocityPrice.property
  dsimp only [unsmoothedTransferPrice]
  positivity

/-- The entry threshold pays both for the convolution buffer and for the
block-dependent price after division by the next amplitude. -/
def unsmoothedTransferThreshold : ℝ :=
  min (coupledMomentWidth A.radius b.ε)
    ((unsmoothedTransferPrice A b)⁻¹ ^ ((1 / 64 : ℝ)⁻¹))

theorem unsmoothedTransferThreshold_spec : 0 < unsmoothedTransferThreshold A b ∧
    unsmoothedTransferThreshold A b ≤ 1 := by
  have hη := coupledMomentWidth_spec A.radius_pos b.ε_pos
  exact ⟨lt_min hη.1 (Real.rpow_pos_of_pos (inv_pos.mpr (transferPrice_pos A b)) _),
    (min_le_left _ _).trans hη.2.1⟩

/-- Native recentering and dilation preserve the fixed physical buffer
radius. Equal radii therefore give literally the same entrance threshold. -/
theorem unsmoothedTransferThreshold_of_radius (A' : TransferAtlas n M ι)
    (radius : A.radius = A'.radius) :
    unsmoothedTransferThreshold A b = unsmoothedTransferThreshold A' b := by
  simp only [unsmoothedTransferThreshold, unsmoothedTransferPrice, transferMomentPrice, radius]

theorem transferPrice_paid {h : ℝ} (hh : 0 < h) (hentry : h ≤ unsmoothedTransferThreshold A b) :
    unsmoothedTransferPrice A b * h ^ (1 / 64 : ℝ) ≤ 1 := by
  have hK := transferPrice_pos A b
  have small : h ≤ (unsmoothedTransferPrice A b)⁻¹ ^ ((1 / 64 : ℝ)⁻¹) :=
    hentry.trans (min_le_right _ _)
  have H := Real.rpow_le_rpow hh.le small (by norm_num : 0 ≤ (1 / 64 : ℝ))
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hK.le) (by norm_num : (1 / 64 : ℝ) ≠ 0)] at H
  exact (mul_le_mul_of_nonneg_left H hK.le).trans_eq (mul_inv_cancel₀ hK.ne')

private theorem rescaledPosition_smooth (W : M → Y) (hW : ContMDiff IM IY ∞ W) (μ : ℝ) :
    ContMDiff IM IY ∞ (μ • W) :=
  (show ContDiff ℝ ∞ (fun v : Y ↦ μ • v) from contDiff_id.const_smul μ).contMDiff.comp hW

/-- Every incoming tensor order propagates at the actual, unsmoothed
position from its source tables and the joint finite correction estimate.
The bound retains the extra `h^(1/64)` before the next normalization. -/
theorem unsmoothedTransfer_full_jet (g : MetricData) (Fstar W V : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (hV : ContMDiff IM IY ∞ V)
    {μ h u v : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) (hentry : h ≤ unsmoothedTransferThreshold A b)
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h ^ b.ε)
    (src : TransferSourceTables A b g Fstar W μ h u)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (obs : TransferObservation A b e z)
    (corr : TransferCorrectionAt A b g Fstar W V μ h u v e z) (k : ℕ) (hk : k ≤ b.grade) :
    v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e
      (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (installedPosition Fstar W μ + μ • V) x)) z‖ ≤
        unsmoothedTransferPrice A b * h ^ (65 / 32 + 1 / 64 : ℝ) := by
  let F := installedPosition Fstar W μ
  let D := originalTransferDemand g F μ h
  let pair := smoothedCorrectionPair b.grade (u * h ^ b.ε) A.part A.chart A.cutoff W D
  let Fs := installedPosition Fstar pair.1 μ
  have hF : ContMDiff IM IY ∞ F := hstar.add (rescaledPosition_smooth W hW μ)
  have hdef (p : M) : (μ ^ 2)⁻¹ • originalResidual g F p = h • D.val p :=
    originalTransferDemand_spec g F μ h hh p
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D hdef
  have spec := smoothedCorrectionPair_spec b.grade (u * h ^ b.ε) A.part A.chart A.maximal
    A.subordinate A.cutoff (fun i ↦ (A.regular i).1) (fun i ↦ (A.regular i).2.1)
    (fun i ↦ (A.regular i).2.2) W hW D hD
  have hS : ContMDiff IM IY ∞ pair.1 := spec.2.2.1
  have hFs : ContMDiff IM IY ∞ Fs := hstar.add (rescaledPosition_smooth pair.1 hS μ)
  have moments := smoothedCorrectionPair_joint_moments_explicit A.chart A.maximal A.part
    A.subordinate A.cutoff A.radius_pos A.regular A.plateau b.grade b.overlap
    b.partitionPrice b.transitionPrice 1 1 b.partitionPrice.property b.transitionPrice.property
    zero_le_one zero_le_one b.ε b.ε_pos h u v μ hh (hentry.trans (min_le_left _ _)) hu hu1 hv.le
    g F W hF hW D hdef src.tensor src.position e he z hz obs.overlap obs.partition obs.transition
  have hC : 0 < transferMomentPrice A b := transferMomentPrice_pos A b
  exact actual_transfer_full_tensor_contraction e he g F Fs (W - pair.1) V hF hFs (hW.sub hS) hV
    h μ hμ (installed_map_difference Fstar W pair.1 μ) D pair.2 spec.2.2.2
    (fun y _ ↦ hdef (e.symm y)) z hz b.grade k hk hh
    (hentry.trans (unsmoothedTransferThreshold_spec A b).2) hv hu hu1 hratio b.ε_pos.le
    b.grade_slack hC.le b.comparisonPrice.property hC.le b.velocityPrice.property
    (moments k hk).1 (corr.1 k hk) (fun j hj ↦ (moments j (hj.trans hk)).2.2)
    (fun j hj ↦ corr.2 j (hj.trans hk))

/-- Cancel the next amplitude in the whole tensor jet norm. The resulting
estimate has the standardized bound one in every order admitted on entry. -/
theorem unsmoothedTransfer_normalize {h T : ℝ} (hh : 0 < h)
    (hentry : h ≤ unsmoothedTransferThreshold A b)
    (hT : T ≤ unsmoothedTransferPrice A b * h ^ (65 / 32 + 1 / 64 : ℝ)) :
    T / h ^ (65 / 32 : ℝ) ≤ 1 := by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mpr
  rw [one_mul]
  rw [Real.rpow_add hh] at hT
  apply hT.trans
  calc
    _ = (unsmoothedTransferPrice A b * h ^ (1 / 64 : ℝ)) * h ^ (65 / 32 : ℝ) := by ring
    _ ≤ 1 * h ^ (65 / 32 : ℝ) := mul_le_mul_of_nonneg_right
      (transferPrice_paid A b hh hentry) (Real.rpow_nonneg hh.le _)
    _ = _ := one_mul _

/-- A price paid at the entrance is paid at every later operation of the
same block, with the global amplitude index running across all switches. -/
theorem transferThreshold_of_block_entry (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 ≤ 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) {first j : ℕ} (hj : first ≤ j)
    (hfirst : h first ≤ unsmoothedTransferThreshold A b) :
    h j ≤ unsmoothedTransferThreshold A b := by
  apply le_trans _ hfirst
  rw [amplitude_closed_form h h0 hnext j, amplitude_closed_form h h0 hnext first]
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (pow_le_pow_right₀ (by norm_num) hj)

/-- Installation commutes with taking the next position; the physical
increment in the full Gram is exactly `μ • V j`. -/
theorem installedPosition_step (Fstar : M → Y) (W V : ℕ → M → Y) (μ : ℝ)
    (step : ∀ j, W (j + 1) = W j + V j) (j : ℕ) :
    installedPosition Fstar (W (j + 1)) μ = installedPosition Fstar (W j) μ + μ • V j := by
  simp only [installedPosition, step j, smul_add, add_assoc]

/-- Smoothness of all previously accumulated positions follows along the
actual history, including the arbitrary smooth starting position. -/
theorem accumulatedPosition_smooth (W V : ℕ → M → Y) (hW0 : ContMDiff IM IY ∞ (W 0))
    (hV : ∀ j, ContMDiff IM IY ∞ (V j)) (step : ∀ j, W (j + 1) = W j + V j) :
    ∀ j, ContMDiff IM IY ∞ (W j) := by
  intro j
  induction j with
  | zero => exact hW0
  | succ j ih => rw [step j]; exact ih.add (hV j)

/-- Real homogeneity of the operator norm, with the jet codomain explicit.
This lets scalar normalization use the same seminorm and scalar action as
the Fréchet derivative of the full bilinear tensor. -/
private theorem real_jet_norm_smul {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (c : ℝ) (L : U [×k]→L[ℝ] Z) : ‖c • L‖ = |c| * ‖L‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- Bounds on one observation chart may be consumed at any later chart
or center for which that operation has the stated local prices. -/
theorem unsmoothedPhysicalSeries_jet (g : MetricData) (Fstar : M → Y) (W V : ℕ → M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW0 : ContMDiff IM IY ∞ (W 0))
    (hV : ∀ j, ContMDiff IM IY ∞ (V j)) (step : ∀ j, W (j + 1) = W j + V j)
    {μ : ℝ} (hμ : μ ≠ 0) (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 ≤ 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) {first j : ℕ} (hj : first ≤ j)
    (hfirst : h first ≤ unsmoothedTransferThreshold A b)
    {u v : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h j ^ b.ε)
    (src : TransferSourceTables A b g Fstar (W j) μ (h j) u)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (obs : TransferObservation A b e z)
    (corr : TransferCorrectionAt A b g Fstar (W j) (V j) μ (h j) u v e z)
    (k : ℕ) (hk : k ≤ b.grade) :
    let F := fun l ↦ installedPosition Fstar (W l) μ
    let T := chartTensorField e (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (F (j + 1)) x)
    v ^ k * ‖iteratedFDeriv ℝ k T z‖ ≤ unsmoothedTransferPrice A b * h j ^ (65 / 32 + 1 / 64 : ℝ) ∧
    unsmoothedTransferPrice A b * h j ^ (1 / 64 : ℝ) ≤ 1 ∧
    v ^ k * ‖iteratedFDeriv ℝ k (chartTensorField e (physicalDividedResidual g F μ h (j + 1))) z‖ ≤ 1 := by
  intro F T
  have hpos (l : ℕ) : 0 < h l := by
    rw [amplitude_closed_form h h0 hnext l]
    exact Real.rpow_pos_of_pos h0 _
  have hentry := transferThreshold_of_block_entry A b h h0 h1 hnext hj hfirst
  have reg := accumulatedPosition_smooth W V hW0 hV step
  have hout : v ^ k * ‖iteratedFDeriv ℝ k T z‖ ≤
      unsmoothedTransferPrice A b * h j ^ (65 / 32 + 1 / 64 : ℝ) := by
    dsimp only [T, F]
    rw [installedPosition_step Fstar W V μ step j]
    exact unsmoothedTransfer_full_jet A b g Fstar (W j) (V j) hstar (reg j) (hV j) hμ (hpos j)
      hentry hu hu1 hv hratio src e he z hz obs corr k hk
  refine ⟨hout, transferPrice_paid A b (hpos j) hentry, ?_⟩
  have hF : ContMDiff IM IY ∞ (F (j + 1)) :=
    hstar.add (rescaledPosition_smooth (W (j + 1)) (reg (j + 1)) μ)
  have hT : ContDiffAt ℝ k T z := by
    change ContDiffAt ℝ k (chartTensorField e ((μ ^ 2)⁻¹ • originalResidual g (F (j + 1)))) z
    rw [chartTensorField_smul]
    exact (((chartTensorField_originalResidual_contDiffOn e he g (F (j + 1)) hF).const_smul
      (μ ^ 2)⁻¹).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have scale : chartTensorField e (physicalDividedResidual g F μ h (j + 1)) =
      (h (j + 1))⁻¹ • T := by
    change chartTensorField e (physicalDividedResidual g F μ h (j + 1)) =
      (h (j + 1))⁻¹ • chartTensorField e ((μ ^ 2)⁻¹ • originalResidual g (F (j + 1)))
    rw [← chartTensorField_smul]
    apply congrArg (chartTensorField e)
    funext x
    simp only [physicalDividedResidual, Pi.smul_apply, mul_inv_rev, smul_smul]
  rw [scale, iteratedFDeriv_const_smul_apply hT,
    real_jet_norm_smul (h (j + 1))⁻¹ (iteratedFDeriv ℝ k T z),
    abs_of_pos (inv_pos.mpr (hpos (j + 1))), hnext j]
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    unsmoothedTransfer_normalize A b (hpos j) hentry hout

/-- Export both physical slots on any material chart at this operation.
The coefficient is booked at block entry and the same threshold pays it.
Neither the chart, its observation coordinate, nor its unit vectors need
be reused by the next operation. -/
theorem unsmoothedPhysicalSeries_outgoing (g : MetricData) (Fstar : M → Y) (W V : ℕ → M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW0 : ContMDiff IM IY ∞ (W 0))
    (hV : ∀ j, ContMDiff IM IY ∞ (V j)) (step : ∀ j, W (j + 1) = W j + V j)
    {μ : ℝ} (hμ : μ ≠ 0) (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 ≤ 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) {first j : ℕ} (hj : first ≤ j)
    (hfirst : h first ≤ unsmoothedTransferThreshold A b)
    {u v : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h j ^ b.ε)
    (src : TransferSourceTables A b g Fstar (W j) μ (h j) u)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (obs : TransferObservation A b e z)
    (corr : TransferCorrectionAt A b g Fstar (W j) (V j) μ (h j) u v e z)
    (p q : X) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    let F := fun l ↦ installedPosition Fstar (W l) μ
    ‖chartBilinCoefficient e (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (F (j + 1)) x) p q z‖ ≤
      unsmoothedTransferPrice A b * h j ^ (65 / 32 + 1 / 64 : ℝ) ∧
      unsmoothedTransferPrice A b * h j ^ (1 / 64 : ℝ) ≤ 1 := by
  intro F
  let T := chartTensorField e (fun x ↦ (μ ^ 2)⁻¹ • originalResidual g (F (j + 1)) x) z
  obtain ⟨out, paid, _⟩ := unsmoothedPhysicalSeries_jet A b g Fstar W V hstar hW0 hV step
    hμ h h0 h1 hnext hj hfirst hu hu1 hv hratio src e he z hz obs corr 0 (Nat.zero_le _)
  have hT : ‖T‖ ≤ unsmoothedTransferPrice A b * h j ^ (65 / 32 + 1 / 64 : ℝ) := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using out
  refine ⟨?_, paid⟩
  change ‖T p q‖ ≤ _
  calc
    ‖T p q‖ ≤ ‖T p‖ * ‖q‖ := (T p).le_opNorm q
    _ ≤ ‖T p‖ := mul_le_of_le_one_right (norm_nonneg _) hq
    _ ≤ ‖T‖ * ‖p‖ := T.le_opNorm p
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hp
    _ ≤ _ := hT

/-- In a dilated chart the outgoing normalized tensor bound evaluates the
actual native derivative and the independently prescribed metric. The center
and both unit observation vectors are chosen at the current operation. -/
theorem unsmoothedPhysicalSeries_native_gram (g : MetricData) (Fstar : M → Y) (W V : ℕ → M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW0 : ContMDiff IM IY ∞ (W 0))
    (hV : ∀ j, ContMDiff IM IY ∞ (V j)) (step : ∀ j, W (j + 1) = W j + V j)
    {μ : ℝ} (hμ : μ ≠ 0) (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 ≤ 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ)) {first j : ℕ} (hj : first ≤ j)
    (hfirst : h first ≤ unsmoothedTransferThreshold A b)
    {u v : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hratio : v / u ≤ h j ^ b.ε)
    (src : TransferSourceTables A b g Fstar (W j) μ (h j) u)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) (y p q : X) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hz : c + (s : ℝ) • y ∈ e.target) (obs : TransferObservation A b e (c + (s : ℝ) • y))
    (corr : TransferCorrectionAt A b g Fstar (W j) (V j) μ (h j) u v e (c + (s : ℝ) • y)) :
    let F := fun l ↦ installedPosition Fstar (W l) μ
    let z := c + (s : ℝ) • y
    let J := inverseChartTangent e z
    let D := fderiv ℝ (nativePosition (F (j + 1) ∘ (e.symm : X → M)) c s) y
    ‖(μ ^ 2 * h (j + 1))⁻¹ * (g.inner (e.symm z) (J p) (J q) - inner ℝ (D p) (D q))‖ ≤ 1 := by
  intro F z J D
  let T := chartTensorField e (physicalDividedResidual g F μ h (j + 1)) z
  have hF : ContMDiff IM IY ∞ (F (j + 1)) := hstar.add (rescaledPosition_smooth (W (j + 1))
    (accumulatedPosition_smooth W V hW0 hV step (j + 1)) μ)
  have component := physicalDividedResidual_native_component g F μ h (j + 1) hF e he c s y p q hz
  change chartBilinCoefficient e (physicalDividedResidual g F μ h (j + 1)) p q z =
    (μ ^ 2 * h (j + 1))⁻¹ * (g.inner (e.symm z) (J p) (J q) - inner ℝ (D p) (D q)) at component
  rw [← component]
  obtain ⟨_, _, normalized⟩ := unsmoothedPhysicalSeries_jet A b g Fstar W V hstar hW0 hV step
    hμ h h0 h1 hnext hj hfirst hu hu1 hv hratio src e he z hz obs corr 0 (Nat.zero_le _)
  have hT : ‖T‖ ≤ 1 := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using normalized
  change ‖T p q‖ ≤ 1
  exact ((T p).le_opNorm q).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans
    ((T.le_opNorm p).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hT)))

/-- Every map in the outgoing estimates is definitionally chosen from the
physical sequence and equals its finite partial sum. This is an equality of
functions and hence it may be used inside `originalResidual` or `mfderiv`. -/
theorem installedPosition_partialSum (Fstar : M → Y) (W V : ℕ → M → Y) (μ : ℝ)
    (step : ∀ j, W (j + 1) = W j + V j) (j : ℕ) :
    installedPosition Fstar (W j) μ = fun x ↦ installedPosition Fstar (W 0) μ x +
      ∑ l ∈ Finset.range j, μ • V l x :=
  Endpoint.actualIterate_eq_partialSum (fun l ↦ installedPosition Fstar (W l) μ)
    (fun l x ↦ μ • V l x) (fun l x ↦ congrFun (installedPosition_step Fstar W V μ step l) x) j

/-- The pointwise limit used by the endpoint is the limit of exactly the
installed positions in the tensor estimates, including nonzero `W 0`. -/
theorem installedPosition_tendsto_physicalSum (Fstar : M → Y) (W V : ℕ → M → Y) (μ : ℝ)
    (step : ∀ j, W (j + 1) = W j + V j) (x : M) (hs : Summable (fun l ↦ μ • V l x)) :
    Tendsto (fun j ↦ installedPosition Fstar (W j) μ x) atTop
      (𝓝 (installedPosition Fstar (W 0) μ x + ∑' l, μ • V l x)) :=
  Endpoint.actualIterate_tendsto_series (fun l ↦ installedPosition Fstar (W l) μ)
    (fun l x ↦ μ • V l x) (fun l y ↦ congrFun (installedPosition_step Fstar W V μ step l) y) x hs

#print axioms unsmoothedTransfer_full_jet
#print axioms unsmoothedPhysicalSeries_jet
#print axioms unsmoothedPhysicalSeries_outgoing
#print axioms unsmoothedPhysicalSeries_native_gram
#print axioms installedPosition_tendsto_physicalSum

end CriticalEmbedding.Convergence
