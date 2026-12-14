import CriticalEmbedding.Coefficients.NativeComparisonPrices

/-!
# Prepaid interpolation on the original material flight

The finite row and frame prices determine one common entrance for every
subsequent state and center. The selected room and observation collar are
kept fixed. The same moment interpolation gives the row, its first
derivative and the frame on each admitted smaller flight.
-/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology BigOperators InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open CriticalEmbedding.NewBatch09

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M] [Fintype idx]
  {count : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
  {atlas : BufferedScalarAtlas idx n M} {U : PrefixChartCollars atlas count}
  (rooms : FundedPolarChartCover atlas U patch)
  (g : Reference.Draft.Metric n M)
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

theorem FundedPolarChartCover.integral_gaussian_flight_threshold (stage:ℕ)
    (J:ℕ) (rowLow rowHigh frameFirst frameHigh K limit η b:ℝ)
    (frameFirstNonneg:0≤frameFirst) (frameHighNonneg:0≤frameHigh)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    let κ:=fixedSmoothingKernel (volume:Measure Model) 1 zero_lt_one 511
    let fee:=1+|rowLow*kernelGainConstant volume κ J+rowHigh*kernelTailConstant volume κ 512| + |rowHigh|
    let motion:=min η (min limit ((1/8)/(1+|K|)))
    ∃ entry>0,entry≤1 ∧ ∀ (blocks:PhysicalTransferBlocks atlas)
      (centers:idx→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1)
      (F₀:M→Target) (μ:ℝ) (state:State),
      PhysicalIterationStandard atlas centers width small blocks.block g F₀ ((width:ℝ)*μ) stage state →
      (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
      let β:=state.width*state.amplitude^(blocks.block stage).ε
      let u:=β*state.amplitude^(blockExponent stage/1024)
      0<u ∧ 4*u≤β ∧ 2*β≤atlas.radius ∧
      ∀ (par:PhysicalFeedbackParameters n stage) (z:ℝ),sampledFeedbackBand true par z →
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
  let α:ℝ:=blockExponent stage/1024
  let gain:=physicalFeedbackMargin stage-α-blockExponent stage/512
  let roomFee:=min (gap/4) ((1:ℝ)/4)
  have alphaPos:0<α:=div_pos (blockExponent_pos stage) (by norm_num)
  have gainPos:0<gain:=by
    dsimp only [gain,α,physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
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
    (div_pos (blockExponent_pos stage) (by norm_num : 0<(2048:ℝ)))
  obtain ⟨frameCap,framePos,radii⟩:=feedback_flight_radius_cap stage (2*b) frameFirst gap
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
    exact Real.rpow_le_one state.positive.le state.small.le (div_nonneg (blockExponent_pos stage).le (by norm_num))
  have uPos:0<u:=mul_pos betaPos (Real.rpow_pos_of_pos state.positive _)
  have fraction:state.amplitude^α≤roomFee:=by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1) state.positive le_rfl
      (blockExponent_pos stage) roomPos hCollar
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

private theorem first_flight_field_slice {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (field:Model→X→L[ℝ]Y) (y:Model) (J:ℕ)
    (w u t:Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w) (C A η:ℝ)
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
    (w u t:Scale) (tu:(t:ℝ)≤u) (uw:(u:ℝ)≤w)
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

/-- Only the observation costs change. The represented smoothing pair,
block grade and exponent are retained. -/
def materialObservationBlocks (blocks aux : ℕ → TransferBlock) (k : ℕ) : TransferBlock :=
  { (blocks k) with
    overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
    transitionPrice := (aux k).transitionPrice }

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
