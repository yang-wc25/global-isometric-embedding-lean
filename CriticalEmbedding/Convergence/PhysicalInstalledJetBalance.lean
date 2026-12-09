import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# The installed reference enters at its own geometric scale

The finite installation may choose its charts, scale and reference map
jointly to meet its shape windows. At that same scale, the remaining slow
debit and the Gram errors of the actual consecutive maps add to the original
metric residual. This identity holds in the space of full bilinear forms.

Differentiating this finite sum includes both inverse-chart frames and
the derivatives of both consecutive maps. Only the already measured stage
errors and the slow remainder enter the price. The initial displacement
vanishes, so no small bound for the reference Hessian is needed to start
the scheduler. The initial amplitude and the error allowances may be chosen
before the entire installation, including its material scale.
-/

noncomputable section
open Filter Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) installedBalanceSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

local instance (priority := 2200) installedBalanceAddGroup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : AddGroup (ChartForm X) :=
  (installedBalanceSeminorm (X := X)).toAddCommGroup.toAddGroup

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- A physical original residual in equal native source and target units,
prior to division by any slope. -/
def nativeInstallationMetric (g : MetricData) (F : M → Y) (e : OpenPartialHomeomorph M X)
    (c : X) (s : {r : ℝ // 0 < r}) : X → ChartForm X :=
  fun y ↦ chartTensorField e (originalResidual g F) (c + (s : ℝ) • y)

def nativeInstallationDebit (H : Debit) (e : OpenPartialHomeomorph M X)
    (c : X) (s : {r : ℝ // 0 < r}) : X → ChartForm X :=
  fun y ↦ maximalTensorCoordinates e H (c + (s : ℝ) • y)

/-- The slow debit not purchased by the finite installation, divided by the
square of the requested terminal slope. -/
def nativeInstallationRemainder (g : MetricData) (F₀ : M → Y) (H : ℕ → Debit)
    (m : ℕ) (μ : ℝ) (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) : X → ChartForm X :=
  fun y ↦ (μ^2)⁻¹ • (nativeInstallationMetric g F₀ e c s y -
    ∑ i ∈ Finset.range m, nativeInstallationDebit (H i) e c s y)

/-- The full Gram increment minus the purchased debit, measured in this
stage's own units and expressed on the same final material chart. -/
def nativeInstallationStage (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) : X → ChartForm X :=
  fun y ↦ chartTensorField e (ActualMetricHistory.stageError F H slope i) (c + (s : ℝ) • y)

/-- The two Gram terms in the stage row are forced by the actual consecutive
maps. This equality holds before taking norms or derivatives. -/
theorem nativeInstallationStage_eq (g : MetricData) (F : ℕ → M → Y) (H : ℕ → Debit)
    (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) :
    nativeInstallationStage F H slope i e c s =
      ((slope i)^2)⁻¹ • (nativeInstallationMetric g (F i) e c s -
        nativeInstallationMetric g (F (i+1)) e c s - nativeInstallationDebit (H i) e c s) := by
  funext y
  ext p q
  let z := c + (s : ℝ) • y
  let x := e.symm z
  let v := inverseChartTangent e z p
  let w := inverseChartTangent e z q
  change ((slope i)^2)⁻¹ * (inducedMetric (I := IM) (F (i+1)) x v w -
      inducedMetric (I := IM) (F i) x v w - H i x v w) =
    ((slope i)^2)⁻¹ * ((g.inner x v w - inducedMetric (I := IM) (F i) x v w) -
      (g.inner x v w - inducedMetric (I := IM) (F (i+1)) x v w) - H i x v w)
  ring

/-- On a true normal stage, the stage row retains both the second-form
term and the self-Gram of the complete displacement. -/
theorem nativeInstallationStage_of_normal [BoundarylessManifold IM M]
    (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (Z : M → Y)
    (install : F (i+1) = F i + Z) (e : OpenPartialHomeomorph M X) (c : X)
    (s : {r : ℝ // 0 < r}) (y p q : X) (hF : ContMDiff IM IY ∞ (F i))
    (hZ : ContMDiffAt IM IY 1 Z (e.symm (c + (s : ℝ) • y)))
    (normal : ∀ᶠ x in 𝓝 (e.symm (c + (s : ℝ) • y)), Z x ∈ normalSpace (I := IM) (F i) x) :
    let z := c + (s : ℝ) • y
    let x := e.symm z
    let v := inverseChartTangent e z p
    let w := inverseChartTangent e z q
    nativeInstallationStage F H slope i e c s y p q = ((slope i)^2)⁻¹ *
      (-2 * inner ℝ ((trueSecondForm (I := IM) (F i) hF x
        (symmetricSquareProduct (TangentSpace IM x) v w) : Y)) (Z x) +
        inducedMetric (I := IM) Z x v w - H i x v w) := by
  intro z x v w
  exact ActualMetricHistory.stageError_of_normal_step F H slope i Z install x hF hZ normal v w

private theorem weightedInstallation_telescope {T : Type*} [AddCommGroup T] [Module ℝ T]
    (R H : ℕ → T) (slope : ℕ → ℝ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ i < m, 0 < slope i) :
    (μ^2)⁻¹ • R m = (μ^2)⁻¹ • (R 0 - ∑ i ∈ Finset.range m, H i) -
      ∑ i ∈ Finset.range m, (slope i / μ)^2 •
        (((slope i)^2)⁻¹ • (R i - R (i+1) - H i)) := by
  have tel (l : ℕ) : (∑ i ∈ Finset.range l, (R i - R (i+1))) = R 0 - R l := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih]; abel
  have scale (i : ℕ) (hi : i ∈ Finset.range m) :
      (slope i / μ)^2 * ((slope i)^2)⁻¹ = (μ^2)⁻¹ := by
    field_simp [hμ.ne', (hs i (Finset.mem_range.mp hi)).ne'] <;> ring
  have total : (∑ i ∈ Finset.range m, (slope i / μ)^2 •
      (((slope i)^2)⁻¹ • (R i - R (i+1) - H i))) =
      (μ^2)⁻¹ • ∑ i ∈ Finset.range m, (R i - R (i+1) - H i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i hi ↦ by rw [smul_smul, scale i hi])
  rw [total, Finset.sum_sub_distrib, tel, ← smul_sub]
  congr 1
  abel

/-- On the final installation chart the divided residual in the true
physical multiplier sμ is the slow remainder minus the sum of all measured
finite stage errors. All equalities are in the full bilinear operator space. -/
theorem nativeInstallation_balance (g : MetricData) (F : ℕ → M → Y) (H : ℕ → Debit)
    (slope : ℕ → ℝ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) :
    chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart e c s) y =
      nativeInstallationRemainder g (F 0) H m μ e c s y -
        ∑ i ∈ Finset.range m, (slope i / μ)^2 • nativeInstallationStage F H slope i e c s y := by
  rw [physicalMultiplier_nativeHistory g (F m) μ e he c s hy]
  simp only [nativeInstallationStage_eq g F H slope, Pi.smul_apply, Pi.sub_apply]
  exact weightedInstallation_telescope (fun i ↦ nativeInstallationMetric g (F i) e c s y)
    (fun i ↦ nativeInstallationDebit (H i) e c s y) slope m hμ hslope

/-- Differentiating the actual stage sum is legitimate from the smooth
finite maps and their smooth purchased debits. The physical atlas, chart
center and material scale in every term are identical. -/
theorem nativeInstallation_balance_jet (g : MetricData) (F : ℕ → M → Y) (H : ℕ → Debit)
    (slope : ℕ → ℝ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i)
    (hF : ∀ i ≤ m, ContMDiff IM IY ∞ (F i))
    (hH : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i))
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) (k : ℕ) :
    iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart e c s)) y =
      iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ e c s) y -
        ∑ i ∈ Finset.range m, (slope i / μ)^2 •
          iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e c s) y := by
  let S := nativeInstallationRemainder g (F 0) H m μ e c s
  let E := fun i ↦ nativeInstallationStage F H slope i e c s
  let weight := fun i ↦ (slope i / μ)^2
  let part : ℕ → X → ChartForm X := fun i z ↦ weight i • E i z
  have aff : ContDiffAt ℝ ∞ (fun z : X ↦ c + (s : ℝ) • z) y :=
    (contDiff_const.add (((s : ℝ) • ContinuousLinearMap.id ℝ X).contDiff)).contDiffAt
  have hz : c + (s : ℝ) • y ∈ e.target := hy
  have Rreg (i : ℕ) (hi : i ≤ m) : ContDiffAt ℝ k (nativeInstallationMetric g (F i) e c s) y :=
    (((chartTensorField_originalResidual_contDiffOn e he g (F i) (hF i hi)).contDiffAt
      (e.open_target.mem_nhds hz)).comp y aff).of_le (by simp)
  have Hreg (i : ℕ) (hi : i ∈ Finset.range m) : ContDiffAt ℝ k (nativeInstallationDebit (H i) e c s) y :=
    (((maximalTensorCoordinates_contDiffOn he (hH i (Finset.mem_range.mp hi)).2).contDiffAt
      (e.open_target.mem_nhds hz)).comp y aff).of_le (by simp)
  have hS : ContDiffAt ℝ k S y := by
    change ContDiffAt ℝ k (fun z : X ↦ (μ^2)⁻¹ •
      (nativeInstallationMetric g (F 0) e c s z -
        ∑ i ∈ Finset.range m, nativeInstallationDebit (H i) e c s z)) y
    exact ((Rreg 0 (Nat.zero_le m)).sub
      (ContDiffAt.sum (f := fun i ↦ nativeInstallationDebit (H i) e c s) Hreg)).const_smul ((μ^2)⁻¹)
  have hE (i : ℕ) (hi : i ∈ Finset.range m) : ContDiffAt ℝ k (E i) y := by
    change ContDiffAt ℝ k (nativeInstallationStage F H slope i e c s) y
    rw [nativeInstallationStage_eq g F H slope i e c s]
    change ContDiffAt ℝ k (fun z : X ↦ ((slope i)^2)⁻¹ •
      (nativeInstallationMetric g (F i) e c s z -
       nativeInstallationMetric g (F (i+1)) e c s z - nativeInstallationDebit (H i) e c s z)) y
    have him := Finset.mem_range.mp hi
    exact (((Rreg i him.le).sub (Rreg (i+1) (by omega))).sub (Hreg i hi)).const_smul (((slope i)^2)⁻¹)
  have mix (i : ℕ) (hi : i ∈ Finset.range m) : ContDiffAt ℝ k (part i) y := by
    change ContDiffAt ℝ k (fun z : X ↦ weight i • E i z) y
    exact (hE i hi).const_smul (weight i)
  have germ : chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart e c s) =ᶠ[𝓝 y]
      S - (fun z : X ↦ ∑ i ∈ Finset.range m, part i z) :=
    Filter.eventuallyEq_of_mem ((nativeChart e c s).open_target.mem_nhds hy)
      (fun _ hz' ↦ nativeInstallation_balance g F H slope m hμ hslope e he c s hz')
  change iteratedFDeriv ℝ k _ y = iteratedFDeriv ℝ k S y -
    ∑ i ∈ Finset.range m, weight i • iteratedFDeriv ℝ k (E i) y
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_sub_apply (f := S) (g := fun z : X ↦ ∑ i ∈ Finset.range m, part i z)
      hS (ContDiffAt.sum (f := part) mix),
    iteratedFDeriv_fun_sum_apply (f := part) mix]
  apply congrArg (fun Z : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) (ChartForm X) ↦
    iteratedFDeriv ℝ k S y - Z)
  apply Finset.sum_congr rfl
  intro i hi
  change iteratedFDeriv ℝ k (fun z : X ↦ weight i • E i z) y = _
  exact iteratedFDeriv_const_smul_apply' (a := weight i) (hE i hi)

/-- Charge the slow remainder and each realized error in their own chart
operator norms. No value or derivative of the final residual is required
in this estimate's input. -/
theorem nativeInstallation_jet_le (g : MetricData) (F : ℕ → M → Y) (H : ℕ → Debit)
    (slope : ℕ → ℝ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i)
    (hF : ∀ i ≤ m, ContMDiff IM IY ∞ (F i))
    (hH : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i))
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target)
    (k : ℕ) (d : ℝ) (error : ℕ → ℝ)
    (slow : ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ e c s) y‖ ≤ d)
    (stages : ∀ i < m, ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e c s) y‖ ≤ error i) :
    ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) (F m) (nativeChart e c s)) y‖ ≤
      d + installationErrorCharge μ slope error m := by
  rw [nativeInstallation_balance_jet g F H slope m hμ hslope hF hH e he c s hy k]
  refine (norm_sub_le _ _).trans (add_le_add slow ((norm_sum_le _ _).trans ?_))
  apply Finset.sum_le_sum
  intro i hi
  letI : IsBoundedSMul ℝ (X →L[ℝ] ℝ) :=
    .of_norm_smul_le (fun c f ↦ ContinuousLinearMap.opNorm_smul_le c f)
  letI : IsBoundedSMul ℝ (ChartForm X) :=
    .of_norm_smul_le (fun c (f : X →L[ℝ] X →L[ℝ] ℝ) ↦
      ContinuousLinearMap.opNorm_smul_le c f)
  have bound := ContinuousMultilinearMap.opNorm_smul_le ((slope i / μ)^2)
    (iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e c s) y)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (slope i / μ))] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (stages i (Finset.mem_range.mp hi)) (sq_nonneg (slope i / μ)))

/-- Pull a zeroth-order bound back from every dilated observation point to the physical cutoff. -/
theorem chartHistoryTensor_le_of_native_cutoff (A : BufferedScalarAtlas ι n M)
    (g : MetricData) (F : M → Y) (μ h : ℝ) (c : ι → X) (s : {r : ℝ // 0 < r})
    (native : ∀ i, ∀ y ∈ A.observationSet c s i,
      ‖chartHistoryTensor g ((s : ℝ) * μ) F (A.nativeCharts c s i) y‖ ≤ h) :
    ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h := by
  intro i z hz
  let y := nativeCoordinateHomeomorph (c i) s z
  have point : c i + (s : ℝ) • y = z := (nativeCoordinateHomeomorph (c i) s).symm_apply_apply z
  have hy : y ∈ A.observationSet c s i := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s)
    rw [nativeOuterCutoff_tsupport]
    change c i + (s : ℝ) • y ∈ tsupport (A.cutoff i)
    rwa [point]
  have target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hy
  have estimate := native i y hy
  change ‖chartHistoryTensor g ((s : ℝ) * μ) F (nativeChart (A.chart i) (c i) s) y‖ ≤ h at estimate
  rwa [physicalMultiplier_nativeHistory g F μ (A.chart i) (A.smoothChart i) (c i) s target,
    point] at estimate

/-- The measured slow remainder and the actual Gram increments pay the zeroth-order
physical chart bound on the entire cutoff of the same installed terminal map. -/
theorem installed_chartHistoryTensor_le (A : BufferedScalarAtlas ι n M) (g : MetricData)
    (F : ℕ → M → Y) (D : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ)
    {μ h : ℝ} (hμ : 0 < μ) (hh : 0 ≤ h) (hslope : ∀ j < m, 0 < slope j)
    (hF : ∀ j ≤ m, ContMDiff IM IY ∞ (F j))
    (hD : ∀ j < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (D j))
    (c : ι → X) (s : {r : ℝ // 0 < r})
    (slow : ∀ i, ∀ y ∈ A.observationSet c s i,
      ‖nativeInstallationRemainder g (F 0) D m μ (A.chart i) (c i) s y‖ ≤ h / 2)
    (stages : ∀ j < m, ∀ i, ∀ y ∈ A.observationSet c s i,
      ‖nativeInstallationStage F D slope j (A.chart i) (c i) s y‖ ≤
        initialStageTolerance μ slope m (h / 2) j) :
    ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ (F m) (A.chart i) z‖ ≤ h := by
  apply chartHistoryTensor_le_of_native_cutoff A g (F m) μ h c s
  intro i y hy
  have target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hy
  have estimate := nativeInstallation_jet_le g F D slope m hμ hslope hF hD
    (A.chart i) (A.smoothChart i) (c i) s target 0 (h / 2)
    (initialStageTolerance μ slope m (h / 2))
    (by simpa only [norm_iteratedFDeriv_zero] using slow i y hy)
    (fun j hj ↦ by simpa only [norm_iteratedFDeriv_zero] using stages j hj i y hy)
  rw [norm_iteratedFDeriv_zero] at estimate
  have half : 0 ≤ h / 2 := div_nonneg hh (by norm_num)
  have charge := initialStageTolerance_charge slope m half hμ hslope
  change ‖chartHistoryTensor g ((s : ℝ) * μ) (F m) (nativeChart (A.chart i) (c i) s) y‖ ≤ h
  exact estimate.trans (by linarith only [charge])

/-- The fixed installed chart may already have been selected to satisfy
geometric shape margins. Its actual finite debit and error jets at orders
0 through the first grade suffice to start the global physical state at
exactly that scale and origin. -/
theorem physicalBlockEntrance_of_installed_jets (A : BufferedScalarAtlas ι n M)
    (b : ℕ → TransferBlock) (g : MetricData) (threshold : ℕ → ℝ) (ρ : ℝ)
    (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (hentry : h ≤ threshold 0)
    (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hslope : ∀ i < m, 0 < slope i) (hF : ∀ i ≤ m, ContMDiff IM IY ∞ (F i))
    (hH : ∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i))
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (d : ι → ℕ → ℝ) (error : ι → ℕ → ℕ → ℝ)
    (paid : ∀ a k, k ≤ (b 0).grade → d a k + installationErrorCharge μ slope (error a k) m ≤ h)
    (slow : ∀ a, ∀ y ∈ A.observationSet c s a, ∀ k ≤ (b 0).grade,
      ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ (A.chart a) (c a) s) y‖ ≤ d a k)
    (stages : ∀ i < m, ∀ a, ∀ y ∈ A.observationSet c s a, ∀ k ≤ (b 0).grade,
      ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i (A.chart a) (c a) s) y‖ ≤ error a k i) :
    BlockEntrance (PhysicalIterationStandard A c s hs b g (F m) ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0
      (PhysicalIterationState.first h hp hsmall) := by
  refine ⟨?_,hp,hsmall,hentry,?_⟩
  · apply physicalIterationStandard_first A c s hs b g (F m) ((s : ℝ)*μ) (hF m le_rfl) h hp hsmall
    intro a y hy k hk
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    have hz := A.native_window_subset_cutoff c s hs a (subset_closure hy)
    exact (nativeInstallation_jet_le g F H slope m hμ hslope hF hH (A.chart a) (A.smoothChart a)
      (c a) s ((G.regular a).2.2 hz) k (d a k) (error a k) (slow a y hz k hk)
      (fun i hi ↦ stages i hi a y hz k hk)).trans (paid a k hk)
  · rw [PhysicalIterationState.first_low]
    simp

/-- The initial threshold, amplitude and half-amplitude stage allowance
are booked before any reference, installation slopes, geometric windows
or material chart are supplied. Each stage pays in its own slope units.
The produced entrance uses the exact supplied scale of that installation. -/
theorem uniform_physicalBlockEntrance_of_installed_jets (A : BufferedScalarAtlas ι n M)
    (b : ℕ → TransferBlock) (g : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) :
    let h := physicalInitialAmplitude A b analytic ρ hρ
    let threshold := physicalUniformThreshold A b analytic ρ hρ
    let hp : 0 < h := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (m : ℕ) (μ : ℝ), 0 < μ →
      (∀ i < m, 0 < slope i) → (∀ i ≤ m, ContMDiff IM IY ∞ (F i)) →
      (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (H i)) →
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
      (∀ a, ∀ y ∈ A.observationSet c s a, ∀ k ≤ (b 0).grade,
        ‖iteratedFDeriv ℝ k (nativeInstallationRemainder g (F 0) H m μ (A.chart a) (c a) s) y‖ ≤ h/2) →
      (∀ i < m, ∀ a, ∀ y ∈ A.observationSet c s a, ∀ k ≤ (b 0).grade,
        ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i (A.chart a) (c a) s) y‖ ≤
          initialStageTolerance μ slope m (h/2) i) →
      BlockEntrance (PhysicalIterationStandard A c s hs b g (F m) ((s : ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0
        (PhysicalIterationState.first h hp hsmall) := by
  intro h threshold hp hsmall F H slope m μ hμ hslope hF hH c s hs slow stages
  have cost := initialStageTolerance_charge slope m (show 0 ≤ h/2 by positivity) hμ hslope
  exact physicalBlockEntrance_of_installed_jets A b g threshold ρ h hp hsmall
    (physicalInitialAmplitude_spec A b analytic ρ hρ ha).2.2 F H slope m hμ hslope hF hH
    c s hs (fun _ _ ↦ h/2) (fun _ _ ↦ initialStageTolerance μ slope m (h/2))
    (fun _ _ _ ↦ by linarith only [cost]) slow stages

#print axioms installed_chartHistoryTensor_le
#print axioms nativeInstallationStage_of_normal
#print axioms nativeInstallation_balance_jet
#print axioms nativeInstallation_jet_le
#print axioms uniform_physicalBlockEntrance_of_installed_jets

end CriticalEmbedding.Convergence
end
