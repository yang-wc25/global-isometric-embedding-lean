import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.Smoothing.ChartBounds

/-!
# The same comparison operation in native and physical units

Write `σ = s*μ`, where `s` is the physical length of one native unit.
The native installation with position `W` has the physical description
with position `s • W` and parameter `μ`. The actual comparison
displacement, prescribed-metric demand, and complete comparison residual
are transported here through the same scalar and tensor convolutions.
-/

noncomputable section
open Function Set MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Convolution ContDiff BigOperators

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) comparisonUnitFormNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SeminormedAddCommGroup (ChartForm E) :=
  inferInstanceAs (SeminormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- Scalar multiplication in the actual symmetric tangent fibers. -/
def rescaleDemand (t : ℝ) (D : Demand) : Demand :=
  ⟨t • D.val,fun x => ⟨fun v w => congrArg (fun r : ℝ => t*r) ((D.property x).eq v w)⟩⟩

/-- The original prescribed-metric demand divided by the physical amplitude
`μ` is exactly `s²` times the demand divided by the installation amplitude `σ`. -/
theorem originalTransferDemand_change_units (g : Reference.Draft.Metric n M) (F : M → Y)
    (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (h : ℝ) :
    originalTransferDemand g F μ h =
      rescaleDemand ((s : ℝ)^2) (originalTransferDemand g F ((s : ℝ)*μ) h) := by
  have coef : (μ^2)⁻¹ = (s : ℝ)^2 * (((s : ℝ)*μ)^2)⁻¹ := by
    field_simp [s.property.ne',hμ] <;> ring
  apply Subtype.ext
  funext x
  ext v w
  change h⁻¹*((μ^2)⁻¹*originalResidual g F x v w) =
    (s : ℝ)^2*(h⁻¹*((((s : ℝ)*μ)^2)⁻¹*originalResidual g F x v w))
  rw [coef]
  ring

theorem installedPosition_change_units (F W : M → Y) (s μ : ℝ) :
    installedPosition F (s • W) μ = installedPosition F W (s*μ) := by
  unfold installedPosition
  rw [smul_smul,mul_comm μ s]

/-- Constant output factors commute with the actual Bochner integrals,
including their totalized values for nonsummable input. -/
private theorem chartKernelIntegral_const_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ν : Measure X) (K : X → ℝ) (t : ℝ) (f : X → Z) :
    chartKernelIntegral ν K (t • f) = t • chartKernelIntegral ν K f := by
  funext z
  change (∫ y, K y • (t • f (z-y)) ∂ν) = t • (∫ y, K y • f (z-y) ∂ν)
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  exact smul_comm _ _ _

theorem chartSmoothing_const_smul (ν : Measure X) (K : X → ℝ)
    (part : SmoothPartitionOfUnity ι IM M univ) (e : ι → OpenPartialHomeomorph M X)
    (θ : ι → X → ℝ) (t : ℝ) (W : M → Y) :
    chartSmoothing ν K part e θ (t • W) = t • chartSmoothing ν K part e θ W := by
  funext x
  change chartSmoothing ν K part e θ (t • W) x = t • chartSmoothing ν K part e θ W x
  rw [chartSmoothing_eq_sum,chartSmoothing_eq_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have input : cutoffCoordinateInput (e i) (θ i) (t • W) = t • cutoffCoordinateInput (e i) (θ i) W := by
    funext z
    exact smul_comm (θ i z) t (W ((e i).symm z))
  change part i x • chartKernelIntegral ν K (cutoffCoordinateInput (e i) (θ i) (t • W)) (e i x) =
    t • (part i x • chartKernelIntegral ν K (cutoffCoordinateInput (e i) (θ i) W) (e i x))
  rw [input,chartKernelIntegral_const_smul]
  exact smul_comm _ _ _

private theorem maximalChartTensorSmoothing_rescaleDemand (ν : Measure X) (K : X → ℝ)
    (part : SmoothPartitionOfUnity ι IM M univ) (e : ι → OpenPartialHomeomorph M X)
    (θ : ι → X → ℝ) (t : ℝ) (D : Demand) (x : M) :
    maximalChartTensorSmoothing ν K part e θ (continuousTensorSection (rescaleDemand t D).val) x =
      t • maximalChartTensorSmoothing ν K part e θ (continuousTensorSection D.val) x := by
  unfold maximalChartTensorSmoothing
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let input := maximalTensorInput (e i) (θ i) (continuousTensorSection D.val)
  have scaled : maximalTensorInput (e i) (θ i) (continuousTensorSection (rescaleDemand t D).val) = t • input := by
    funext z
    have coords : maximalTensorCoordinates (e i) (continuousTensorSection (rescaleDemand t D).val) z =
        t • maximalTensorCoordinates (e i) (continuousTensorSection D.val) z := by
      ext v w
      rfl
    change θ i z • maximalTensorCoordinates (e i) (continuousTensorSection (rescaleDemand t D).val) z =
      t • (θ i z • maximalTensorCoordinates (e i) (continuousTensorSection D.val) z)
    rw [coords]
    exact smul_comm _ _ _
  let B := chartKernelIntegral ν K input
  have restore : maximalTensorReconstruct (e i) (t • B) x = t • maximalTensorReconstruct (e i) B x := by
    ext v w
    rfl
  unfold maximalChartTensorTerm
  rw [scaled,chartKernelIntegral_const_smul,restore]
  exact smul_comm _ _ _

/-- Both entries of a single coupled physical smoothing commute with their
respective output scalars in the very same chart assembly. -/
theorem smoothedCorrectionPair_change_units (A : BufferedScalarAtlas ι n M)
    (m : ℕ) (width s : ℝ) (W : M → Y) (D : Demand) :
    let pair := smoothedCorrectionPair m width A.part A.chart A.cutoff W D
    smoothedCorrectionPair m width A.part A.chart A.cutoff (s • W) (rescaleDemand (s^2) D) =
      (s • pair.1,rescaleDemand (s^2) pair.2) := by
  intro pair
  apply Prod.ext
  · exact chartSmoothing_const_smul volume _ A.part A.chart A.cutoff s W
  · apply Subtype.ext
    funext x
    exact congrArg (fun T : TangentForm X x => T.toLinearMap₁₂)
      (maximalChartTensorSmoothing_rescaleDemand volume _ A.part A.chart A.cutoff (s^2) D x)

private theorem mvfderiv_const_smul_value (t : ℝ) (V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (x : M) (v : TangentSpace IM x) :
    mvfderiv IM (t • V) x v = t • (mvfderiv IM V x v) := by
  let L := t • ContinuousLinearMap.id ℝ Y
  have hL : MDifferentiableAt IY IY L (V x) := L.differentiableAt.mdifferentiableAt
  change mvfderiv IM ((L : Y → Y) ∘ V) x v = _
  rw [mvfderiv_comp x hL ((hV x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,L.fderiv] <;> rfl

/-- Rescaling the actual correction by `s` changes the full comparison
residual by `s²`. The linear cross term and the quadratic Gram term
are both evaluated at the same physical comparison. -/
theorem comparisonResidual_change_units (F V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (D : Demand) (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (h : ℝ) :
    comparisonResidual (I := IM) h μ (rescaleDemand ((s : ℝ)^2) D) F ((s : ℝ) • V) =
      (s : ℝ)^2 • comparisonResidual (I := IM) h ((s : ℝ)*μ) D F V := by
  funext x
  ext v w
  let dF := mvfderiv IM F x
  let dV := mvfderiv IM V x
  let dU := mvfderiv IM ((s : ℝ) • V) x
  change h*((s : ℝ)^2*D.val x v w) -
      μ⁻¹*(inner ℝ (dF v) (dU w) + inner ℝ (dU v) (dF w)) - inner ℝ (dU v) (dU w) =
    (s : ℝ)^2*(h*D.val x v w - ((s : ℝ)*μ)⁻¹*(inner ℝ (dF v) (dV w) + inner ℝ (dV v) (dF w)) -
      inner ℝ (dV v) (dV w))
  have scale (u : TangentSpace IM x) : dU u = (s : ℝ) • dV u := mvfderiv_const_smul_value _ V hV x u
  rw [scale v,scale w]
  simp only [real_inner_smul_left,real_inner_smul_right]
  field_simp [s.property.ne',hμ] <;> ring

/-- In the physical packet and the dimensionless native packet the actual
input position is identical, the two smoothed placements coincide, and
the complete residual of the installed correction has exactly the `s²`
factor. All four objects use the selected physical width `s*b`. -/
theorem physicalComparison_same_operation (A : BufferedScalarAtlas ι n M)
    (g : Reference.Draft.Metric n M) (F W V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (s : {r : ℝ // 0 < r}) {μ : ℝ} (hμ : μ ≠ 0) (h b : ℝ) (m : ℕ) :
    let σ := (s : ℝ)*μ
    let Fn := installedPosition F W σ
    let Fp := installedPosition F ((s : ℝ) • W) μ
    let Dn := originalTransferDemand g Fn σ h
    let Dp := originalTransferDemand g Fp μ h
    let Qn := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W Dn
    let Qp := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff ((s : ℝ) • W) Dp
    let Cn := installedPosition F Qn.1 σ
    let Cp := installedPosition F Qp.1 μ
    Fn = Fp ∧ Dp = rescaleDemand ((s : ℝ)^2) Dn ∧
      Qp = ((s : ℝ) • Qn.1,rescaleDemand ((s : ℝ)^2) Qn.2) ∧ Cn = Cp ∧
      comparisonResidual (I := IM) h μ Qp.2 Cp ((s : ℝ) • V) =
        (s : ℝ)^2 • comparisonResidual (I := IM) h σ Qn.2 Cn V := by
  intro σ Fn Fp Dn Dp Qn Qp Cn Cp
  have installed : Fp = Fn := installedPosition_change_units F W _ μ
  have demand : Dp = rescaleDemand ((s : ℝ)^2) Dn := by
    change originalTransferDemand g Fp μ h = _
    rw [installed]
    exact originalTransferDemand_change_units g Fn s hμ h
  have pair : Qp = ((s : ℝ) • Qn.1,rescaleDemand ((s : ℝ)^2) Qn.2) := by
    change smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff ((s : ℝ) • W) Dp = _
    rw [demand]
    exact smoothedCorrectionPair_change_units A m _ _ W Dn
  have comparison : Cp = Cn := by
    change installedPosition F Qp.1 μ = _
    rw [pair]
    exact installedPosition_change_units F Qn.1 _ μ
  refine ⟨installed.symm,demand,pair,comparison.symm,?_⟩
  rw [comparison,pair]
  exact comparisonResidual_change_units Cn V hV Qn.2 s hμ h

end CriticalEmbedding.Convergence
end
