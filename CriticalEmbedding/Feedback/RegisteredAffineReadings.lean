import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-! The entry price of the second slot cannot be chosen after the
   installed amplitude.  Interpolate the projected affine row of the
   actual chart instead of pricing the raw Hessian by the reciprocal
   installation slope. -/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
open MeasureTheory GlobalEmbedding.Offline
open scoped MeasureTheory

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {qFrame : ℕ} {Idx : Type*} [Fintype Idx]
  {atlas : BufferedScalarAtlas Idx n M}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Pnt" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Output" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,Pnt)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Rad₁" => {x : ℝ // 0 < x}

private theorem affineRow_refine {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (f : Pnt → V →L[ℝ] U)
    (y : Pnt) (J : ℕ) (w u t : Rad₁) (tu : (t:ℝ) ≤ u) (uw : (u:ℝ) ≤ w)
    (fee A η : ℝ) (hη : 0 < η)
    (reg : ContDiffOn ℝ ∞ f (Metric.ball y (4*(u:ℝ))))
    (paid : WeightedJetBound (max 1 J) w (Metric.ball y (4*(u:ℝ))) f fee)
    (base : ‖f y‖ ≤ A) (limit : (1+fee)*((t:ℝ)/(u:ℝ)) ≤ η) :
    (∀ z∈Metric.closedBall y (t:ℝ), ‖f z-f y‖ ≤ η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) f (A+η) := by
  have inc : Metric.closedBall y (u:ℝ) ⊆ Metric.ball y (4*(u:ℝ)) :=
    Metric.closedBall_subset_ball (by linarith only [u.property])
  have coarse : WeightedJetBound (max 1 J) w (Metric.closedBall y (u:ℝ)) f fee :=
    ⟨paid.1,fun k hk z hz => paid.2 k hk z (inc hz)⟩
  have hp : 0 < 1+fee := add_pos_of_pos_of_nonneg one_pos paid.1
  have price : (1+fee)*((t:ℝ)/(w:ℝ)) ≤ η :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left t.property.le u.property uw) hp.le).trans limit
  have fits : (t:ℝ) ≤ η*(w:ℝ)/(1+fee) := by
    apply (le_div_iff₀ hp).mpr
    apply (div_le_iff₀ w.property).mp
    calc
      (t:ℝ)*(1+fee)/(w:ℝ) = (1+fee)*((t:ℝ)/(w:ℝ)) := by ring
      _ ≤ η := price
  exact (normal_row_price_on_refined_ball f y J w (u:ℝ) u.property fee coarse
    (fun z hz => (reg.contDiffAt (Metric.isOpen_ball.mem_nhds (inc hz))).differentiableAt (by simp))
    A η base hη).2 t (le_min tu (le_min (tu.trans uw) fits))

private def registeredMotionPrice (n J : ℕ) (lo hi frame : ℝ) : ℝ :=
  let kernel := fixedSmoothingKernel (volume:Measure (E n)) 1 zero_lt_one 511
  1 + |lo*kernelGainConstant volume kernel J + hi*kernelTailConstant volume kernel 512| +
    |hi| + |frame|

/-- The shape prices, motion cap and collar depend on the grade and the
old chart family; they are fixed before the stage amplitude, the spatial
center, the late height and the actual installation. -/
private theorem registered_single_flight (J stage : ℕ) (lo hi frame b η gap : ℝ)
    (hb : 0 < b) (hη : 0 < η) (hg : 0 < gap) :
    ∃ entry > (0:ℝ), ∀ (c : Idx → Pnt) (s : Rad₁) (small : (s:ℝ) ≤ 1)
      (block : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F : M → Target) (μ : ℝ) (state : State),
    PhysicalIterationStandard atlas c s small block g F ((s:ℝ)*μ) stage state →
    (block stage).ε = blockExponent stage / 2048 →
    state.amplitude ≤ entry →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
    blockExponent stage - blockExponent stage/256 ≤ x →
    let β := state.width*state.amplitude^(block stage).ε
    let u := β*state.amplitude^(blockExponent stage/1024)
    let t := b*Real.sqrt (state.amplitude^x)
    0 < β ∧ β ≤ 1 ∧ 2 * β ≤ atlas.radius ∧ 0 < u ∧ 4*u ≤ β ∧ 4*u ≤ gap ∧
    0 < t ∧ t ≤ u ∧ (∀ k : ℕ, (u/β)^(512+k) ≤ β) ∧
    registeredMotionPrice n J lo hi frame * (t/u) ≤ η := by
  let α := blockExponent stage/1024
  let gain := physicalFeedbackMargin stage-α-blockExponent stage/512
  let price := registeredMotionPrice n J lo hi frame
  have paid : 1 ≤ price := by
    dsimp only [price, registeredMotionPrice]
    have h₀ : ∀ r : ℝ, 1 ≤ 1 + |r| + |hi| + |frame| := by
      intro r
      linarith only [abs_nonneg r, abs_nonneg hi, abs_nonneg frame]
    exact h₀ _
  have hα : 0 < α := div_pos (blockExponent_pos stage) (by norm_num)
  have hg₁ : 0 < gain := by
    dsimp only [gain, α, physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
  have hβ : 0 < blockExponent stage / 2048 :=
    div_pos (blockExponent_pos stage) (by norm_num)
  let guard := min (gap/4) (1/4)
  have live : 0 < guard := lt_min (by linarith) (by norm_num)
  obtain ⟨_,_,room⟩ := fixedSourceThreshold_spec (show (0:ℝ) ≤ 2 by norm_num)
    hβ atlas.radius_pos
  refine ⟨min (fixedSourceThreshold 2 (blockExponent stage/2048) atlas.radius)
    (min (fixedSourceThreshold 1 α guard) (fixedSourceThreshold (b*price) gain (min η 1))),
    lt_min (fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 2) hβ atlas.radius_pos).1
      (lt_min (fixedSourceThreshold_spec zero_le_one hα live).1
        (fixedSourceThreshold_spec (mul_nonneg hb.le (zero_le_one.trans paid)) hg₁
          (lt_min hη zero_lt_one)).1),?_⟩
  intro c s small block g F μ state std exponent entered par x floorX β u t
  obtain ⟨bp,bu,up,_,root,_,_,_,moments,spend⟩ :=
    native_flight_interpolation_window std exponent par x floorX
  have radius : 2*β ≤ atlas.radius := by
    have cap : state.amplitude^(blockExponent stage/2048)*2 ≤ atlas.radius := by
      simpa only [one_mul,mul_one,pow_one] using
        room state.amplitude 1 state.positive (entered.trans (min_le_left _ _))
          zero_lt_one le_rfl 1 le_rfl 2 (by norm_num) le_rfl
    have drop : β ≤ state.amplitude^(blockExponent stage/2048) := by
      dsimp only [β]
      rw [exponent]
      exact mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) state.width_le_one
    linarith only [cap,drop]
  have guards := entered.trans (min_le_right _ _)
  have ratio : state.amplitude^α ≤ guard := by
    simpa only [one_mul] using native_interpolation_buffer_fee (w:=1)
      state.positive le_rfl (blockExponent_pos stage) live (guards.trans (min_le_left _ _))
  have inner : 4*u ≤ β := by
    have ok := mul_le_mul_of_nonneg_left (ratio.trans (min_le_right _ _)) bp.le
    change 4*(β*state.amplitude^α) ≤ β
    linarith only [ok]
  have fits : 4*u ≤ gap := by
    have ok : β*state.amplitude^α ≤ gap/4 :=
      (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) bu).trans
        (ratio.trans (min_le_left _ _))
    change 4*(β*state.amplitude^α) ≤ gap
    linarith only [ok]
  have ht : 0 < t := mul_pos hb root
  have budget : price*(t/u) ≤ min η 1 := by
    calc
      _ = (b*price)*(Real.sqrt (state.amplitude^x)/u) := by dsimp only [t]; ring
      _ ≤ _ := spend (b*price) (mul_nonneg hb.le (zero_le_one.trans paid)) (min η 1)
        (lt_min hη zero_lt_one) (guards.trans (min_le_right _ _))
  have short : t ≤ u := (div_le_one up).mp
    ((le_mul_of_one_le_left (div_nonneg ht.le up.le) paid).trans (budget.trans (min_le_right _ _)))
  exact ⟨bp,bu,radius,up,inner,fits,ht,short,moments,budget.trans (min_le_left _ _)⟩

/-- Purchase all three tables for the *same* affine normal chart on its
actual observation ball.  The motion tariff does not depend on the late
prefix charge H, or on the map, amplitude, center, guard or marked site
chosen after the price.  The amplitude ceiling may depend on H.
Unlike the initial band at stage zero this applies in particular to the
first genuine failure, at stage one. -/
theorem FundedPolarChartCover.registered_affine_readings
    [T2Space M] [CompactSpace M] [BoundarylessManifold IM M]
    {q : ℕ} {Z : Type*} {collars : PrefixChartCollars atlas q} {patch : Z → Set M}
    (rooms : FundedPolarChartCover atlas collars patch)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Pnt)
    (stage m J : ℕ) (ord : 1 ≤ J) (L α early room U A B K b η : ℝ)
    (hα : 0 < α) (he : 0 ≤ early) (hl : 0 ≤ room) (hu : 0 ≤ U)
    (ha : 0 ≤ A) (hf : 0 ≤ B) (hk : 0 ≤ K) (hb : 0 < b) (hη : 0 < η) :
    ∃ entry > (0:ℝ), ∀ H : ℝ, 0 ≤ H → ∃ slopeCap > (0:ℝ),
    ∀ (block : ℕ → TransferBlock) (order : ℕ),
      (block stage).grade = m → J+514 ≤ order →
    ∀ (c : Idx → Pnt) (s : Rad₁) (small : (s:ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ slopeCap →
    ∀ (g : Reference.Draft.Metric n M) (F : M → Target), ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ (state : State) (check : ℝ),
    PhysicalCorrectionOrderAt atlas c s block g F μ L α check stage order state →
    ‖state.low atlas c s‖ ≤ room →
    PhysicalIterationStandard atlas c s small block g F ((s:ℝ)*μ) stage state →
    (block stage).ε = blockExponent stage/2048 → state.amplitude ≤ entry →
    let β := state.width*state.amplitude^(block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ a ∈ rooms.centers, let i := rooms.chart a
    let e := native.chart i
    let f₀ := nativePosition (F ∘ ((atlas.chart i).symm : Pnt→M)) (c i) s
    ∀ y : Pnt, c i + (s:ℝ) • y ∈ Metric.ball (atlas.chart i a) (rooms.radius a/8) →
    (∀ z∈atlas.observationSet c s i, ∀ k ≤ J+513,
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) f₀ z‖ ≤ early+1+(if k=0 then H else 1)) →
    ∀ (actual : Pnt → Output →L[ℝ] Target) (N : NormalMeanChart Fibre qFrame Fbar e σ),
      ‖actual y‖ ≤ U → ‖N.frame y‖ ≤ 1 → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖ ≤ A → ‖fderiv ℝ N.row y‖ ≤ B →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∃ ht : 0 < t, t ≤ 1 ∧ V ⊆ atlas.observationSet c s i ∩ e.target ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound J ⟨t,ht⟩ V N.row (A+η) ∧
      WeightedJetBound J ⟨t,ht⟩ V (fderiv ℝ N.row) (B+η) ∧
      WeightedJetBound J ⟨t,ht⟩ V N.frame (1+η) := by
  obtain ⟨lo,_,hi,_,_,_,fr,_,_,_,prices⟩ :=
    initial_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=tensor) (qFrame:=qFrame)
      m (J+513) α L early room U A B K hα he hl hu ha hf hk
  obtain ⟨gap,hgap,collar⟩ := rooms.native_interpolation_collars
  obtain ⟨entry,hentry,flight⟩ :=
    registered_single_flight (atlas:=atlas) J stage lo hi fr b η gap hb hη hgap
  refine ⟨entry,hentry,?_⟩
  intro H hH
  obtain ⟨cap,hcap,pay⟩ := prices H hH
  refine ⟨cap,hcap,?_⟩
  intro block order grade enough c s small μ positive under g F smooth state check
    source low std exponent entered β native σ current demand pair Fbar a live i e f₀
    y marked curvature actual N actualCap frameCap affine metric inverse atRow atFirst par x floorX t V
  let u := β*state.amplitude^(blockExponent stage/1024)
  obtain ⟨bw,bu,buffer,uh,four,reach,ht,tu,moments,paid⟩ :=
    flight c s small block g F μ state std exponent entered par x floorX
  change 0 < u at uh
  change 4*u ≤ β at four
  change 4*u ≤ gap at reach
  change t ≤ u at tu
  have ub : u ≤ β := by linarith only [uh,four]
  let O := Metric.ball y (4*u)
  obtain ⟨_,_,roomOK,around⟩ := collar a live c s small
  have inside : O ⊆ atlas.observationSet c s i ∩ e.target :=
    fun _ hz => roomOK (around (4*u) reach y marked (Metric.ball_subset_closedBall hz))
  have hy : y ∈ O := Metric.mem_ball_self (by linarith only [uh])
  have fits : O ⊆ Metric.closedBall y β :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨_,first,high,_,frame⟩ := pay block stage order grade (by omega) c s small μ positive
    under g F smooth state check source low bw bu buffer i O O Metric.isOpen_ball Subset.rfl
    (convex_ball y (4*u)) inside (fun z hz k hk' => curvature z (inside hz).1 k (by omega))
    y hy fits actual actualCap N affine metric inverse atRow atFirst
  obtain ⟨chartSmooth,immersed⟩ :=
    prepaid_physical_chart_immersion Fbar (source.native_source small).1
      (source.native_source small).2.1 e (native.maximal i)
  have sr : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine
      chartSmooth immersed).mono (fun _ hz => (inside hz).2)
  have sf : ContDiffOn ℝ ∞ N.frame O :=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion tensor Fbar e σ y actual N affine
      chartSmooth immersed).mono (fun _ hz => (inside hz).2)
  let κ := fixedSmoothingKernel (volume:Measure Pnt) 1 zero_lt_one 511
  let R := lo*kernelGainConstant volume κ J + hi*kernelTailConstant volume κ 512
  have allowance (C : ℝ) (ok : 1+C ≤ 1+|R|+|hi|+|fr|) : (1+C)*(t/u) ≤ η :=
    (mul_le_mul_of_nonneg_right ok (div_nonneg ht.le uh.le)).trans paid
  have row := affineRow_refine N.row y J ⟨β,bw⟩ ⟨u,uh⟩ ⟨t,ht⟩ tu ub hi A η hη sr
    ⟨high.1,fun k hk' => high.2 k (by omega)⟩ atRow
    (allowance hi (by linarith only [abs_nonneg R,le_abs_self hi,abs_nonneg fr]))
  have derivative := normal_derivative_on_feedback_ball N.row y J ord ⟨β,bw⟩ ⟨u,uh⟩ ⟨t,ht⟩
    tu moments lo B hi η hη sr
    (fun z hz => by simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using first.2 1 le_rfl z hz)
    first.1 atFirst ⟨high.1,fun k hk' => high.2 k (by omega)⟩
    (allowance R (by linarith only [le_abs_self R,abs_nonneg hi,abs_nonneg fr]))
  have cols := affineRow_refine N.frame y J ⟨β,bw⟩ ⟨u,uh⟩ ⟨t,ht⟩ tu ub fr 1 η hη sf
    ⟨frame.1,fun k hk' => frame.2 k (by omega)⟩ frameCap
    (allowance fr (by linarith only [abs_nonneg R,abs_nonneg hi,le_abs_self fr]))
  have sub : V ⊆ O := Metric.closedBall_subset_ball (by linarith only [tu,uh])
  exact ⟨ht,tu.trans (ub.trans bu),sub.trans inside,
    fun z hz => ⟨row.1 z hz,derivative.1 z hz,cols.1 z hz⟩,row.2,derivative.2,cols.2⟩

#print axioms FundedPolarChartCover.registered_affine_readings

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
