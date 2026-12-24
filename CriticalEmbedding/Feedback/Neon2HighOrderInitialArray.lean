import CriticalEmbedding.Feedback.Neon2FirstArrayBudget
import CriticalEmbedding.Coefficients.NativeMeasuredProjectionPrices
import CriticalEmbedding.Installation.PolarGap
import CriticalEmbedding.Coefficients.NativeElectedBlockProgram
import CriticalEmbedding.Coefficients.NativeInitialAffineFlight

/-! Stage-zero affine row and frame bounds before a later band is chosen. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedVariables false

section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]

variable {g : Reference.Draft.Metric n M}
  {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {bCount : ℕ} {U : PrefixChartCollars atlas bCount} {patch : M → Set M}
  (rooms : FundedPolarChartCover atlas U patch)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n := n) (M := M)
open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
private theorem initial_threshold_for_funded_cover
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b:ℝ)
    (frameFirstNonneg:0≤frameFirst) (frameHighNonneg:0≤frameHigh)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512|+|rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∃ entry>0,entry≤1 ∧ ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) 0 state →
      (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block 0).ε
      let u:=β*state.amplitude^(blockExponent 0/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (z:ℝ),sampledFeedbackBand true par z →
        let d:=b*Real.sqrt (state.amplitude^z)
        0<d ∧ 2*d≤u ∧ 2*d≤1 ∧
        fee*((2*d)/u)≤motion ∧ frameFirst*(2*d)≤η ∧ (1+frameHigh)*((2*d)/u)≤min 1 η ∧
        ∀ a∈rooms.centers,let i:=rooms.chart a
          let point:=fun v:Model => centers i+(width:ℝ) • v
          let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
          ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
            Metric.closedBall y (4*u)⊆point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a/4) ∧
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target := by
  classical
  intro κ fee motion
  obtain ⟨gap,gapPos,geometry⟩:=rooms.native_interpolation_collars
  let α:ℝ:=blockExponent 0/1024
  let gain:=physicalFeedbackMargin 0-α-blockExponent 0/512
  let roomFee:=min (gap/4) ((1:ℝ)/4)
  have alphaPos:0<α:=div_pos (blockExponent_pos 0) (by norm_num)
  have gainPos:0<gain:=by
    dsimp only [gain,α,physicalFeedbackMargin]
    linarith only [blockExponent_pos 0]
  have roomPos:0<roomFee:=lt_min (div_pos gapPos (by norm_num)) (by norm_num)
  have motionPos:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have feeOne:1≤fee:=by
    dsimp only [fee]
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512),
      abs_nonneg rowHigh]
  have doublePos:0<2*b:=mul_pos (by norm_num) bPos
  have rowNonneg:0≤(2*b)*fee:=mul_nonneg doublePos.le (zero_le_one.trans feeOne)
  have frameNonneg:0≤(2*b)*(1+frameHigh):=
    mul_nonneg doublePos.le (add_nonneg zero_le_one frameHighNonneg)
  obtain ⟨atlasCap,atlasPos,atlasOne,taylor⟩:=atlasTaylorWidth_threshold atlas.radius_pos
    (div_pos (blockExponent_pos 0) (by norm_num : 0<(2048:ℝ)))
  obtain ⟨frameCap,framePos,radii⟩:=feedback_flight_radius_cap 0 (2*b) frameFirst gap
    (min 1 η) doublePos frameFirstNonneg gapPos (lt_min zero_lt_one etaPos)
  let collarCap:=fixedSourceThreshold 1 α roomFee
  let rowCap:=fixedSourceThreshold ((2*b)*fee) gain (min motion 1)
  let highCap:=fixedSourceThreshold ((2*b)*(1+frameHigh)) gain (min 1 η)
  have pC:0<collarCap:=(fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) alphaPos roomPos).1
  have pR:0<rowCap:=(fixedSourceThreshold_spec rowNonneg gainPos (lt_min motionPos zero_lt_one)).1
  have pH:0<highCap:=(fixedSourceThreshold_spec frameNonneg gainPos (lt_min zero_lt_one etaPos)).1
  let entry:=min atlasCap (min collarCap (min rowCap (min frameCap highCap)))
  refine ⟨entry,lt_min atlasPos (lt_min pC (lt_min pR (lt_min framePos pH))),
    (min_le_left _ _).trans atlasOne,?_⟩
  intro blocks centers width small F₀ μ state standard exponent under β u
  have hAtlas:=under.trans (min_le_left _ _)
  have afterAtlas:=under.trans (min_le_right _ _)
  have hCollar:=afterAtlas.trans (min_le_left _ _)
  have afterCollar:=afterAtlas.trans (min_le_right _ _)
  have hRow:=afterCollar.trans (min_le_left _ _)
  have bothFrame:=afterCollar.trans (min_le_right _ _)
  have hFrame:=bothFrame.trans (min_le_left _ _)
  have hHigh:=bothFrame.trans (min_le_right _ _)
  have betaPos:0<β:=mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have betaOne:β≤1:=by
    dsimp only [β]
    apply (mul_le_of_le_one_right state.width_pos.le _).trans state.width_le_one
    rw [exponent]
    exact Real.rpow_le_one state.positive.le state.small.le (div_nonneg (blockExponent_pos 0).le (by norm_num))
  have uPos:0<u:=mul_pos betaPos (Real.rpow_pos_of_pos state.positive _)
  have fraction:state.amplitude^α≤roomFee:=by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1) state.positive le_rfl
      (blockExponent_pos 0) roomPos hCollar
  have internal:4*u≤β:=by
    have q:=mul_le_mul_of_nonneg_left (fraction.trans (min_le_right _ _)) betaPos.le
    change 4*(β*state.amplitude^α)≤β
    linarith only [q]
  have room:4*u≤gap:=by
    have q:β*state.amplitude^α≤gap/4:=
      (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) betaOne).trans
        (fraction.trans (min_le_left _ _))
    change 4*(β*state.amplitude^α)≤gap
    linarith only [q]
  have atlasWidth:2*β≤atlas.radius:=by
    dsimp only [β]
    rw [exponent]
    exact (taylor state.amplitude state.width state.positive hAtlas state.width_pos state.width_le_one).2.2
  refine ⟨uPos,internal,atlasWidth,?_⟩
  intro par z band d
  obtain ⟨_,_,_,_,rootPos,_,_,_,_,pay⟩:=native_flight_interpolation_window standard exponent par z band.floor
  have dPos:0<d:=mul_pos bPos rootPos
  have frame:=radii state.positive state.small.le hFrame band.floor
  have eqD:(2*b)*Real.sqrt (state.amplitude^z)=2*d:=by dsimp only [d];ring
  have rowFee:fee*((2*d)/u)≤min motion 1:=by
    calc fee*((2*d)/u)=((2*b)*fee)*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min motion 1:=pay _ rowNonneg _ (lt_min motionPos zero_lt_one) hRow
  have highFee:(1+frameHigh)*((2*d)/u)≤min 1 η:=by
    calc (1+frameHigh)*((2*d)/u)=((2*b)*(1+frameHigh))*(Real.sqrt (state.amplitude^z)/u):=by dsimp only [d];ring
         _≤min 1 η:=pay _ frameNonneg _ (lt_min zero_lt_one etaPos) hHigh
  have inside:2*d≤u:=(div_le_one uPos).mp
    ((le_mul_of_one_le_left (div_nonneg (by positivity) uPos.le) feeOne).trans
      (rowFee.trans (min_le_right _ _)))
  refine ⟨dPos,inside,eqD ▸ frame.2.1,rowFee.trans (min_le_left _ _),
    eqD ▸ frame.2.2.2.trans (min_le_right _ _),highFee,?_⟩
  intro a ha i point native y hy
  obtain ⟨_,_,observations,full⟩:=geometry a ha centers width small
  exact ⟨full (4*u) room y hy,(full (4*u) room y hy).trans observations⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Endpoint.InvoicePrimitives

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_le_of_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : ‖x - y‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have hx : x = (x - y) + y := by
    apply ContinuousLinearMap.ext
    intro v
    exact (sub_add_cancel (x v) (y v)).symm
  calc ‖x‖ = ‖(x - y) + y‖ := congrArg (fun f : E →L[ℝ] F => ‖f‖) hx
       _ ≤ ‖x - y‖ + ‖y‖ := ContinuousLinearMap.opNorm_add_le (x - y) y
       _ ≤ a + b := add_le_add hxy hy

private theorem clm_norm_le_of_dist_le_and_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : _root_.Dist.dist x y ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have h1 : ‖x - y‖ ≤ a := by
    have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
    exact hd.symm ▸ hxy
  exact clm_norm_le_of_sub_le h1 hy

universe u v

section FirstArrayHighOrderRowFrame

private theorem starProjection_eq_of_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K₁ K₂ : Submodule ℝ V} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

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
    rfl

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
  have second := (first.eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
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
    have hRefEq : normRef z = physRef z := by dsimp only [normRef, physRef]; simp only [same]
    rw [hRefEq]; simp only [same]; rw [two]
    simp only [smul_apply, map_smul, smul_smul, mul_inv_rev]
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
    {collar : PrefixChartCollars atlas bCount} {patch : M → Set M}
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
  obtain ⟨entry, hEntryPos, hEntryOne, flight⟩ := initial_threshold_for_funded_cover (g := g) rooms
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
  have affineWitness := affine
  obtain ⟨change, fieldEq, frameEq⟩ := affineWitness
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
  have slopeI : (scale : ℝ) * ‖change‖ ≤ Λ := by
    have hscale : (scale : ℝ) ≤ 1 := βone
    exact (mul_le_of_le_one_left (norm_nonneg change) hscale).trans calibrated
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

end FirstArrayHighOrderRowFrame

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
