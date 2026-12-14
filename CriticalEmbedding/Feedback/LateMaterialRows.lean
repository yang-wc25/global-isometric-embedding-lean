import CriticalEmbedding.Coefficients.NativeLateAffineRows
import CriticalEmbedding.Coefficients.NativePrepaidFlight

/-!
# One terminal slope for all later material readings

The center calibration uses one reader in derivative order one. The
higher reader, which can depend on the stage, determines the allowed
motion and interpolation charges. No price is chosen by inspecting a
later state or its chart. All the fields below belong to the same
smoothed map, its actual normal chart and the same affine correction.
-/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology BigOperators InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.FirstJetClass Installation.PolarGap GlobalEmbedding.NormalPolar
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch09
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype idx]
  {count : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
  {atlas : BufferedScalarAtlas idx n M} {U : PrefixChartCollars atlas count}
  (rooms : FundedPolarChartCover atlas U patch)
  {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {qFrame : ℕ} (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (g : Reference.Draft.Metric n M)
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- The two reader prices are distinct. The first derivative has one
fixed reader price on every block. The larger table is read at this
block's prescribed interpolation order. -/
def FundedPolarChartCover.PaidSpatialReading
    (blocks:PhysicalTransferBlocks atlas) (stage J:ℕ)
    (centers:idx→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
    (μ:ℝ) (F:M→Target) (state:State)
    (U₀ A B K₁ K limit η b Λ:ℝ) : Prop :=
    let β:=state.width*state.amplitude^(blocks.block stage).ε
    let u:=β*state.amplitude^(blockExponent stage/1024)
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers width small
    let σ:=(width:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g current σ state.amplitude
    let pair:=smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (a:M),a∈rooms.centers → let i:=rooms.chart a
      let e:=native.chart i
      let point:=fun v:Model=>centers i+(width:ℝ) • v
      ∀ y:Model,point y∈Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      ∀ (actual:Model→ObsOut→L[ℝ]Target) (N:NormalMeanChart Vg qFrame Fbar e σ),
      ‖actual y‖≤U₀ → ‖N.frame y‖≤1 → AffineMeasuredShapeChart j₀ Fbar e σ y actual N →
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,FullMetricRowJetPrice metric 1 K₁ (N.row y) →
      FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤A → ‖fderiv ℝ N.row y‖≤B →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ),sampledFeedbackBand true par z₀ →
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

/-- The calibration uses the unit reader K₁, independently of the high
reader at J+513. At the selected terminal slope, only a spatial width
must be bought for each later stage. -/
theorem FundedPolarChartCover.prepay_late_spatial_readings
    (moments orders:ℕ→ℕ) (highReader:ℕ→ℝ) (enoughOrder:∀ t,1≤orders t)
    (L₀ a₀ bill low U₀ A B K₁ limit η b:ℝ)
    (hα : 0 < a₀) (hBill : 0 ≤ bill) (hLow : 0 ≤ low) (hU : 0 ≤ U₀)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K₁)
    (limitPos : 0 < limit) (etaPos : 0 < η) (bPos : 0 < b) :
    ∃ Λ ≥ (0:ℝ), ∃ entry : ℕ → ℝ, (∀ t, 0 < entry t ∧ entry t ≤ 1) ∧
    ∀ H:ℝ, 0≤H → ∃ maxμ>0,∀ μ:ℝ,0<μ → μ≤maxμ →
      ∃ widthCap:ℕ→ℝ, (∀ t, 0 < widthCap t ∧ widthCap t ≤ 1) ∧
      ∀ stage:ℕ, let J:=orders stage
      ∀ (blocks:PhysicalTransferBlocks atlas) (order:ℕ),
      (blocks.block stage).grade=moments stage → max 1 (J+513)+1≤order →
      ∀ (centers:idx→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
        (F:M→Target),ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
      PhysicalCorrectionOrderAt atlas centers width blocks.block g F μ L₀ a₀ lowCheck stage order state →
      ‖state.low atlas centers width‖≤low →
      PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
      (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry stage →
      let β:=state.width*state.amplitude^(blocks.block stage).ε
      let prior:=fun i => nativePosition (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width
      β≤widthCap stage →
      (∀ i,∀ z∈atlas.observationSet centers width i,∀ k≤1,
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (prior i) z‖≤bill+1+(if k=0 then H else 1)) →
      (∀ i,∀ k,0<k → k≤max 1 (J+513) → ∀ z∈atlas.observationSet centers width i,
         β^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (prior i) z‖≤1) →
      rooms.PaidSpatialReading (g:=g) (j₀:=j₀) (qFrame:=qFrame) blocks stage J
        centers width small μ F state U₀ A B K₁ (highReader stage) limit η b Λ := by
  classical
  obtain ⟨rowLow,_,rowRate,_,frameLow,hFrameLow,frameRate,hFrameRate,Λ,hΛ,chooseAmplitude⟩ :=
    late_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      a₀ L₀ bill low U₀ A B K₁ hα hBill hLow hU hA hB hK
  choose entry flight using (fun t => rooms.integral_gaussian_flight_threshold (g:=g)
    t (orders t) rowLow (rowRate (moments t) (orders t+513)) frameLow (frameRate (orders t+513))
    (highReader t) limit η b hFrameLow.le (hFrameRate _).le limitPos etaPos bPos)
  refine ⟨Λ,hΛ,entry,fun t=>⟨(flight t).1,(flight t).2.1⟩,?_⟩
  intro H nonneg
  obtain ⟨maxμ,posμ,serve⟩ := chooseAmplitude H nonneg
  refine ⟨maxμ,posμ,?_⟩
  intro μ hpμ cap
  choose widthCap pay using (fun t => serve μ hpμ cap (moments t) (orders t + 513))
  refine ⟨widthCap,fun t=>⟨(pay t).1,(pay t).2.1⟩,?_⟩
  intro stage J blocks order grade enough centers width small F smoothF state lowCheck source lowPaid
    standard exponent used β prior narrow lowCurvature weighted
  unfold FundedPolarChartCover.PaidSpatialReading
  intro β₀ u native σ current demand pair Fbar
    a ha i e point y inner actual N actualUpper frameUpper affine metric inverse _table atRow atFirst
    par z₀ band d E motion G₁ ref row
  let K:=highReader stage
  let rowHigh:=rowRate (moments stage) (J+513)
  let frameHigh:=frameRate (J+513)
  have ord:1≤J:=enoughOrder stage
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,momentsAt,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ band.floor
  obtain ⟨_,four,betaAtlas,test⟩:=(flight stage).2.2 blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ band
  have hd:0<d:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have fit:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨l,lowFee,highFee,_,frameFee⟩:=(pay stage).2.2 blocks.block stage order grade enough
    centers width small g F smoothF state lowCheck source lowPaid βpos βone betaAtlas narrow
    i O O Metric.isOpen_ball Subset.rfl (convex_ball y (4*u)) target
    (fun z hz=>lowCurvature i z (target hz).1)
    (fun k kp ko z hz=>(weighted i k kp ko z (target hz).1).trans (by linarith only [hBill]))
    y atO fit actual actualUpper N affine metric inverse atRow atFirst
  obtain ⟨smooth,imm⟩:=prepaid_physical_chart_immersion Fbar (source.native_source small).1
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
      rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512| + |rowHigh|:= by
    linarith only [abs_nonneg (rowLow*kernelGainConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) J+
        rowHigh*kernelTailConstant volume (fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511) 512),abs_nonneg rowHigh]
  have unit:u≤1:=uβ.trans βone
  have dsmall:d≤limit:=calc
    d=(d/u)*u:=by field_simp [upos.ne']
    _≤d/u:=mul_le_of_le_one_right (div_nonneg hd.le upos.le) unit
    _≤_:=le_mul_of_one_le_left (div_nonneg hd.le upos.le) first
    _≤motion:=rowCost
    _≤limit:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hd,dsmall,subset,l,?_⟩
  exact first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨d,hd⟩
    du uβ momentsAt rowLow rowHigh frameHigh A B motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
    rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
    ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ atRow atFirst frameUpper rowCost frameCost

#print axioms FundedPolarChartCover.prepay_late_spatial_readings

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
