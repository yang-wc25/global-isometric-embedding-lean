import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.PhysicalClassPropagation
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
  exact smul_comm (part i x : ℝ) t
    (chartKernelIntegral ν K (cutoffCoordinateInput (e i) (θ i) W) (e i x))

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

/-- At every order an invertible target homothety acts on the output of
the same continuous multilinear derivative. This identity also holds at
points where an ambient chart representative has no smooth extension. -/
private theorem iteratedFDeriv_positive_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Z) (z : X) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    iteratedFDeriv ℝ k (a • f) z = a • iteratedFDeriv ℝ k f z := by
  let L : Z ≃L[ℝ] Z :=
    { toLinearEquiv := {
        toFun := fun y => a • y
        invFun := fun y => a⁻¹ • y
        map_add' := fun y w => smul_add a y w
        map_smul' := fun t y => smul_comm a t y
        left_inv := fun y => by
          change a⁻¹ • (a • y) = y
          rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
        right_inv := fun y => by
          change a • (a⁻¹ • y) = y
          rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] }
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  change iteratedFDeriv ℝ k (L ∘ f) z = _
  rw [L.iteratedFDeriv_comp_left]
  ext v <;> rfl

private theorem weighted_jet_unit_contraction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Z) (z : X) (k : ℕ) {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ w) :
    w*‖iteratedFDeriv ℝ k (a • f) z‖ ≤ w*‖iteratedFDeriv ℝ k f z‖ := by
  rw [iteratedFDeriv_positive_smul f z k ha,norm_smul,Real.norm_of_nonneg ha.le]
  apply mul_le_mul_of_nonneg_left _ hw
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg (iteratedFDeriv ℝ k f z))

/-- Every standardized incoming coefficient remains bounded by one on
the same chart windows after the change of units. -/
theorem StandardPhysicalClass.change_units (A : TransferAtlas n M ι) (B : TransferBlock)
    (g : Reference.Draft.Metric n M) (F W : M → Y) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h u : ℝ} (hμ : μ ≠ 0) (hu : 0 ≤ u)
    (st : StandardPhysicalClass A B g F W ((s : ℝ)*μ) h u) :
    StandardPhysicalClass A B g F ((s : ℝ) • W) μ h u := by
  have den := originalTransferDemand_change_units g (installedPosition F W ((s : ℝ)*μ)) s hμ h
  have sq1 : (s : ℝ)^2 ≤ 1 := pow_le_one₀ s.property.le hs
  constructor
  · intro i z hz k hk
    rw [installedPosition_change_units,den]
    change u^k*‖iteratedFDeriv ℝ k (chartTensorField (A.chart i) ((s : ℝ)^2 • _)) z‖ ≤ 1
    rw [chartTensorField_smul]
    exact (weighted_jet_unit_contraction _ z k (sq_pos_of_pos s.property) sq1 (pow_nonneg hu _)).trans (st.tensor i z hz k hk)
  · intro i z hz k hk hk'
    exact (weighted_jet_unit_contraction (W ∘ (A.chart i).symm) z (3+k) s.property hs (pow_nonneg hu _)).trans
      (st.position i z hz k hk hk')

/-- The two Taylor input tables alone also transfer when the caller uses
only their top order. Neither table is reconstructed from an output
bound elsewhere in the history. -/
theorem TransferSourceTables.change_units (A : TransferAtlas n M ι) (B : TransferBlock)
    (g : Reference.Draft.Metric n M) (F W : M → Y) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    {μ h u : ℝ} (hμ : μ ≠ 0) (hu : 0 ≤ u)
    (st : TransferSourceTables A B g F W ((s : ℝ)*μ) h u) :
    TransferSourceTables A B g F ((s : ℝ) • W) μ h u := by
  have den := originalTransferDemand_change_units g (installedPosition F W ((s : ℝ)*μ)) s hμ h
  have sq1 : (s : ℝ)^2 ≤ 1 := pow_le_one₀ s.property.le hs
  constructor
  · intro i z hz
    rw [installedPosition_change_units,den]
    change u^B.grade*‖iteratedFDeriv ℝ B.grade (chartTensorField (A.chart i) ((s : ℝ)^2 • _)) z‖ ≤ 1
    rw [chartTensorField_smul]
    exact (weighted_jet_unit_contraction _ z B.grade (sq_pos_of_pos s.property) sq1 (pow_nonneg hu _)).trans (st.tensor i z hz)
  · intro i z hz
    exact (weighted_jet_unit_contraction (W ∘ (A.chart i).symm) z (B.grade+3) s.property hs (pow_nonneg hu _)).trans
      (st.position i z hz)

private def bufferedTransferCharts (G : TransferAtlas n M ι) : BufferedScalarAtlas ι n M :=
  ⟨G.chart,G.maximal,G.part,G.subordinate,G.cutoff,fun i => (G.regular i).1,fun i => (G.regular i).2.1,
    fun i => (G.regular i).2.2,G.radius,G.radius_pos,G.plateau⟩

/-- For an arbitrary observation chart, the comparison and velocity jet
prices can only decrease. The two derivative orders are separate since
the exit grade uses two additional derivatives on the velocity. -/
private theorem operation_jet_contractions (G : TransferAtlas n M ι) (B : TransferBlock)
    (g : Reference.Draft.Metric n M) (F W V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : μ ≠ 0)
    (h u v : ℝ) (hv : 0 ≤ v) (e : OpenPartialHomeomorph M X) (z : X) :
    let tensor := fun U Z : M → Y => fun δ : ℝ =>
      let D := originalTransferDemand g (installedPosition F U δ) δ h
      let Q := smoothedCorrectionPair B.grade (u*h^B.ε) G.part G.chart G.cutoff U D
      chartTensorField e (comparisonResidual (I := IM) h δ Q.2 (installedPosition F Q.1 δ) Z)
    (∀ k : ℕ, v^k*‖iteratedFDeriv ℝ k (tensor ((s : ℝ) • W) ((s : ℝ) • V) μ) z‖ ≤
       v^k*‖iteratedFDeriv ℝ k (tensor W V ((s : ℝ)*μ)) z‖) ∧
    (∀ k : ℕ, v^k*‖iteratedFDeriv ℝ (k+1) (((s : ℝ) • V) ∘ (e.symm : X → M)) z‖ ≤
       v^k*‖iteratedFDeriv ℝ (k+1) (V ∘ (e.symm : X → M)) z‖) := by
  intro tensor
  let width := u*h^B.ε
  have prod : (s : ℝ)*(width/(s : ℝ)) = width := by field_simp [s.property.ne']
  have same := (physicalComparison_same_operation (bufferedTransferCharts G) g F W V hV s hμ h (width/(s : ℝ)) B.grade).2.2.2.2
  rw [prod] at same
  have col : tensor ((s : ℝ) • W) ((s : ℝ) • V) μ = (s : ℝ)^2 • tensor W V ((s : ℝ)*μ) := by
    exact (congrArg (chartTensorField e) same).trans (chartTensorField_smul e _ _)
  have sq1 : (s : ℝ)^2 ≤ 1 := pow_le_one₀ s.property.le hs
  constructor
  · intro k
    rw [col]
    exact weighted_jet_unit_contraction _ z k (sq_pos_of_pos s.property) sq1 (pow_nonneg hv _)
  · intro k
    exact weighted_jet_unit_contraction _ z (k+1) s.property hs (pow_nonneg hv _)

theorem TransferCorrectionAt.change_units (G : TransferAtlas n M ι) (B : TransferBlock)
    (g : Reference.Draft.Metric n M) (F W V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : μ ≠ 0)
    (h u v : ℝ) (hv : 0 ≤ v) (e : OpenPartialHomeomorph M X) (z : X)
    (step : TransferCorrectionAt G B g F W V ((s : ℝ)*μ) h u v e z) :
    TransferCorrectionAt G B g F ((s : ℝ) • W) ((s : ℝ) • V) μ h u v e z := by
  have pair := operation_jet_contractions G B g F W V hV s hs hμ h u v hv e z
  exact ⟨fun k hk => (pair.1 k).trans (step.1 k hk),fun k hk => (pair.2 k).trans (step.2 k hk)⟩

theorem ExitCorrectionAt.change_units (G : TransferAtlas n M ι) (B : TransferBlock) (m : ℕ)
    (g : Reference.Draft.Metric n M) (F W V : M → Y) (hV : ContMDiff IM IY ∞ V)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {μ : ℝ} (hμ : μ ≠ 0)
    (h u v : ℝ) (hv : 0 ≤ v) (e : OpenPartialHomeomorph M X) (z : X)
    (step : ExitCorrectionAt G B m g F W V ((s : ℝ)*μ) h u v e z) :
    ExitCorrectionAt G B m g F ((s : ℝ) • W) ((s : ℝ) • V) μ h u v e z := by
  have pair := operation_jet_contractions G B g F W V hV s hs hμ h u v hv e z
  exact ⟨fun k hk => (pair.1 k).trans (step.1 k hk),fun k hk => (pair.2 k).trans (step.2 k hk)⟩

end CriticalEmbedding.Convergence
end
