import CriticalEmbedding.Coefficients.NativeMeasuredNormalCover

/-! Initial affine thresholds and spatial estimates independent of the chosen Haar menu. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

variable {«D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos}
  {f : M → ReferenceAmbient n}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)}
  {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {U : PrefixChartCollars atlas «D».beforePulse} {qFrame : ℕ}
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "State" => PhysicalIterationState (n := n) (M := M)
open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The initial amplitude is selected from the funded atlas, two row
bounds and the frame bounds. The same entry covers both displaced
bands, the kernel graph and the Taylor width of the physical atlas. -/
theorem FundedPolarChartCover.initial_gaussian_flight_threshold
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

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The tests on a first state are made on the purchased atlas. Both feedback
bands use the same interpolation and observation collars. -/
def FundedPolarChartCover.InitialFlightAt
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b entry:ℝ) : Prop :=
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512|+|rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∀ (blocks:PhysicalTransferBlocks atlas)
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
            Metric.closedBall y (4*u)⊆atlas.observationSet centers width i∩(native.chart i).target

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Buy the interpolation collar, the relative-frame entry and both physical
scales before the held curvature. The first standard state later uses this
entry on the actual installed map. -/
theorem FundedPolarChartCover.initial_affine_flight_purchase
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ valueCost firstCost K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low) (hu:0≤U₀) (hc:0≤valueCost)
    (hf:0≤firstCost) (hk:0≤K) (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,
    ∃ entry>0,entry≤1 ∧ entry≤firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
        m₀ (J+513) L₀ a₀ bill low U₀ valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ := by
  obtain ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,fields⟩:=
    initial_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) a₀ L₀ bill low U₀ valueCost firstCost K hα hb hl hu hc hf hk
  obtain ⟨collar,collarPos,collarOne,across⟩:=rooms.initial_gaussian_flight_threshold (g:=g)
    J r₁ r₂ f₁ f₂ K limit η b f₁pos.le f₂pos.le limitPos etaPos bPos
  let frameEntry:=firstRelativeFrameEntry n (criticalDim n) L₀ a₀ Λ b hα bPos
  have framePos:0<frameEntry:=(firstRelativeFrameEntry_spec n (criticalDim n) L₀ a₀ Λ b hα bPos).1
  refine ⟨r₁,r₁pos,r₂,r₂pos,f₁,f₁pos,f₂,f₂pos,Λ,nonneg,min collar frameEntry,
    lt_min collarPos framePos,(min_le_left _ _).trans collarOne,min_le_right _ _,?_,fields⟩
  intro κ fee motion blocks centers width small F₀ μ state standard exponent used
  exact across blocks centers width small F₀ μ state standard exponent (used.trans (min_le_left _ _))


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
theorem first_flight_field_slice {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (field:Model→X→L[ℝ]Y) (y:Model) (J:ℕ)
    (w u t:Installation.FiniteInstallationFamily.Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w) (C A η:ℝ)
    (smooth:ContDiffOn ℝ ∞ field (Metric.ball y (4*(u:ℝ))))
    (high:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) field C)
    (base:‖field y‖≤A) (hη:0<η) (fee:(1+C)*((t:ℝ)/(u:ℝ))≤η) :
    (∀z∈Metric.closedBall y (t:ℝ),‖field z-field y‖≤η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) field (A+η) := by
  have into:Metric.closedBall y (u:ℝ)⊆Metric.ball y (4*(u:ℝ)):=by
    intro z hz
    exact lt_of_le_of_lt (show _root_.Dist.dist z y≤(u:ℝ) from hz) (by linarith only [u.property])
  have fine:WeightedJetBound (max 1 J) w (Metric.closedBall y (u:ℝ)) field C:=
    ⟨high.1,fun k hk z hz=>high.2 k hk z (into hz)⟩
  have denom:0<1+C:=by linarith only [high.1]
  have paid:(1+C)*((t:ℝ)/(w:ℝ))≤η:=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left t.property.le u.property uw) denom.le).trans fee
  have last:(t:ℝ)≤η*(w:ℝ)/(1+C):=by
    apply (le_div_iff₀ denom).2
    apply (div_le_iff₀ w.property).mp
    calc
      (t:ℝ)*(1+C)/(w:ℝ)=(1+C)*((t:ℝ)/(w:ℝ)):=by ring
      _≤η:=paid
  exact (normal_row_price_on_refined_ball field y J w (u:ℝ) u.property C fine
    (fun z hz=>(smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (into hz))).differentiableAt (by simp))
    A η base hη).2 t (le_min tu (le_min (tu.trans uw) last))

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence in
/-- Apply the interpolation and affine prices on the original observed collar.
The first derivative is paid on the same displaced ball as both vector fields. -/
theorem first_flight_spatial_fields
    {X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (row:Model→X→L[ℝ]Y) (frame:Model→Y→L[ℝ]Z) (y:Model) (J:ℕ) (order:1≤J)
    (w u t:Installation.FiniteInstallationFamily.Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w)
    (moments:∀k:ℕ,((u:ℝ)/(w:ℝ))^(512+k)≤w)
    (r₁ r₂ f₂ A B η frameMotion:ℝ) (hη:0<η) (hFrame:0<frameMotion)
    (sr:ContDiffOn ℝ ∞ row (Metric.ball y (4*(u:ℝ))))
    (sf:ContDiffOn ℝ ∞ frame (Metric.ball y (4*(u:ℝ))))
    (low:WeightedJetBound 1 ⟨1,zero_lt_one⟩ (Metric.ball y (4*(u:ℝ))) row r₁)
    (high:WeightedJetBound (J+513) w (Metric.ball y (4*(u:ℝ))) row r₂)
    (frameHigh:WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) frame f₂)
    (atRow:‖row y‖≤A) (atFirst:‖fderiv ℝ row y‖≤B) (atFrame:‖frame y‖≤1) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let R:=r₁*kernelGainConstant volume κ J+r₂*kernelTailConstant volume κ 512
    (1+|R|+|r₂|)*((t:ℝ)/(u:ℝ))≤η → (1+f₂)*((t:ℝ)/(u:ℝ))≤frameMotion →
    (∀z∈Metric.closedBall y (t:ℝ),‖row z-row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖fderiv ℝ row z-fderiv ℝ row y‖≤η) ∧
    (∀z∈Metric.closedBall y (t:ℝ),‖frame z-frame y‖≤frameMotion) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) row (A+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ row) (B+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) frame (1+frameMotion) := by
  intro κ R fee frameFee
  have ratio:0≤(t:ℝ)/(u:ℝ):=div_nonneg t.property.le u.property.le
  have valueFee:1+r₂≤1+|R|+|r₂|:=by linarith only [abs_nonneg R,le_abs_self r₂]
  have firstFee:1+R≤1+|R|+|r₂|:=by linarith only [le_abs_self R,abs_nonneg r₂]
  have value:=first_flight_field_slice row y J w u t tu uw r₂ A η sr
    ⟨high.1,fun k hk=>high.2 k (by omega)⟩ atRow hη ((mul_le_mul_of_nonneg_right valueFee ratio).trans fee)
  have deriv:=normal_derivative_on_feedback_ball row y J order w u t tu moments r₁ B r₂ η hη sr
    (fun z hz=>by simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl z hz)
    low.1 atFirst high ((mul_le_mul_of_nonneg_right firstFee ratio).trans fee)
  have columns:=first_flight_field_slice frame y J w u t tu uw f₂ 1 frameMotion sf frameHigh atFrame hFrame frameFee
  exact ⟨value.1,deriv.1,columns.1,value.2,deriv.2,columns.2⟩


open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The fixed-cap spatial receipt quantifies over every subsequent position and
terminal scale. It can be retained when the first block and initial map are selected. -/
def FundedPolarChartCover.FirstSpatialBand
    (m₀ J:ℕ) (L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ:ℝ) : Prop :=
  ∀ (blocks:PhysicalTransferBlocks atlas) (order:ℕ),
    (blocks.block 0).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:«ι»→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ),0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width blocks.block g F μ L₀ a₀ lowCheck 0 order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) 0 state →
    (blocks.block 0).ε=blockExponent 0/2048 → state.amplitude≤entry →
    let β:=state.width*state.amplitude^(blocks.block 0).ε
    let u:=β*state.amplitude^(blockExponent 0/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block 0).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      let f₀:=nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      (∀ z∈atlas.observationSet centers width i,
        ∀ k≤max 1 (J+513),‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖≤bill+1+(if k=0 then H else 1)) →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Vg qFrame Fbar e σ),
      ‖actual y‖≤U₀ → ‖N.frame y‖≤1 → AffineMeasuredShapeChart j₀ Fbar e σ y actual N →
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤A → ‖fderiv ℝ N.row y‖≤B →
      ∀ (par:PhysicalFeedbackParameters n 0) (z₀:ℝ),sampledFeedbackBand true par z₀ →
      let d:=2*(b*Real.sqrt (state.amplitude^z₀))
      let E:=Metric.closedBall y d
      let motion:=min η (min limit ((1/8)/(1+|K|)))
      let G₁:=Fbar ∘ (e.symm:Model→M)
      let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
      let row:=physicalMaterialShapeRow j₀ σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ ObsOut)
      ∃ hd:0<d,d≤limit ∧ E⊆atlas.observationSet centers width i∩e.target ∧
      (∃ l:Model→L[ℝ](ObsOut→L[ℝ]ObsOut),‖l‖≤Λ ∧
        N.row=(fun z=>(ContinuousLinearMap.id ℝ ObsOut+l (z-y)).comp (row z)) ∧
        N.frame=(fun z=>(ref z).comp (ContinuousLinearMap.id ℝ ObsOut+l (z-y)).adjoint)) ∧
      (∀z∈E,‖N.row z-N.row y‖≤motion) ∧
      (∀z∈E,‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤motion) ∧
      (∀z∈E,‖N.frame z-N.frame y‖≤min 1 η) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.row (A+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E (fderiv ℝ N.row) (B+motion) ∧
      WeightedJetBound J ⟨d,hd⟩ E N.frame (1+min 1 η)

open MeasureTheory GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- Evaluate the first purchase at the installed state. The two spatial fields,
the derivative, the slope and the entire interpolation collar all refer to the
same chart and the same affine correction. -/
theorem InitialAffineFlightPrices.on_first_band
    (m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low U₀ A B K limit η b:ℝ)
    (rowLow rowHigh frameLow frameHigh Λ entry:ℝ)
    (prices:InitialAffineFlightPrices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) L₀ a₀ bill low U₀ A B K rowLow rowHigh frameLow frameHigh Λ)
    (flight:rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit η b entry)
    (limitPos:0<limit) (etaPos:0<η) :
    ∀ H:ℝ,0≤H → ∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
      m₀ J L₀ a₀ bill low U₀ A B K limit η b Λ entry H maxμ := by
  intro H nonneg
  obtain ⟨maxμ,posμ,pay⟩:=prices H nonneg
  refine ⟨maxμ,posμ,?_⟩
  intro blocks order grade enough centers width small μ hpμ cap F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point f₀
    y inner curvature actual N actualUpper frameUpper affine metric inverse atRow atFirst par z₀ band
    d E motion G₁ ref row
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ band.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ band
  have hd:0<d:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have fit:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=pay blocks.block 0 order grade enough centers width small μ hpμ cap
    g F smoothF state lowCheck source lowPaid βpos βone betaAtlas i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) target
    (fun z hz=>curvature z (target hz).1) y atO fit actual actualUpper N
    affine metric inverse atRow atFirst
  obtain ⟨smooth,imm⟩:=physical_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N affine smooth imm).mono
      (fun z hz=>(target hz).2)
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  have subset:E⊆atlas.observationSet centers width i∩e.target:=
    (Metric.closedBall_subset_closedBall (du.trans (by linarith only [upos] : u≤4*u))).trans obs
  have first:1≤1+|rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
      rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512|+|rowHigh|:=by
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))
  have unit:u≤1:=uβ.trans βone
  have dsmall:d≤limit:=calc
    d=(d/u)*u:=by field_simp [upos.ne']
    _≤d/u:=mul_le_of_le_one_right (div_nonneg hd.le upos.le) unit
    _≤_:=le_mul_of_one_le_left (div_nonneg hd.le upos.le) first
    _≤motion:=rowCost
    _≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hd,dsmall,subset,l,?_⟩
  exact first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨d,hd⟩
    du uβ moments rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
    rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
    ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost

theorem firstRoom_norm_le_shift {X:Type*} [NormedAddCommGroup X] (x y:X) :
    ‖x‖≤‖x-y‖+‖y‖ := by
  calc ‖x‖=‖x-y+y‖:=by rw [sub_add_cancel]
       _≤‖x-y‖+‖y‖:=norm_add_le _ _

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
