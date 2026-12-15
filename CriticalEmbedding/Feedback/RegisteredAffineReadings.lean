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

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms

section LateAffinePrice

section PayHessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance lateFirstRowGroup : NormedAddCommGroup (E d →L[ℝ] V) := inferInstance
private local instance lateFirstRowSpace : NormedSpace ℝ (E d →L[ℝ] V) := inferInstance
private local instance lateSecondRowGroup : NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] V) := inferInstance
private local instance lateSecondRowSpace : NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] V) := inferInstance

end PayHessianSpaces
attribute [local instance 2400] lateFirstRowGroup lateFirstRowSpace lateSecondRowGroup lateSecondRowSpace

set_option synthInstance.maxHeartbeats 280000 in
set_option synthInstance.maxSize 8192 in
private def late_affine_column_price {n₁ : ℕ} {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n₁)) (count j : ℕ) (U p H : ℝ) : ℝ :=
  ∑ i : Fin count, ‖materialRowInsertion tensor i‖ * (2^j * (U*p) * H)

end LateAffinePrice

/-- At the movable tail slots a fixed, already installed slope may enter
the preliminary price. The resulting cap will only be imposed on those
slots, never on the anchor or the first reached packet. -/
private theorem late_affine_correction_table
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Pnt)
    (J:ℕ) (a₀ L₀ μ U₀ firstCost K:ℝ) (hα₀:0<a₀)
    (hu:0≤U₀) (hf:0≤firstCost) (hk:0≤K) :
    let I:=max 1 J
    ∃ lo hi fr : ℝ,
    ∀ (block:ℕ→TransferBlock) (stage order:ℕ), I+1≤order →
    ∀ (centers:Idx→Pnt) (s₀:Rad₁) (small:(s₀:ℝ)≤1),
    ∀ (g₁:Reference.Draft.Metric n M) (F:M→Target),
    ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers s₀ block g₁ F μ L₀ a₀ lowCheck stage order state →
    let β:=state.width*state.amplitude^(block stage).ε
    ∀ (bp:0<β), β≤1 →
    let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s₀ small
    let σ:=(s₀:ℝ)*μ
    let current:=installedPosition F state.position σ
    let demand:=originalTransferDemand g₁ current σ state.amplitude
    let pair:=smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff
      state.position demand
    let Fbar:=installedPosition F pair.1 σ
    ∀ (i:Idx) (Ω B₁:Set Pnt), IsOpen Ω → B₁⊆Ω →
    let e:=native.chart i
    Ω⊆atlas.observationSet centers s₀ i∩e.target →
    ∀ y∈B₁,B₁⊆Metric.closedBall y β → ∀ actual:Pnt→Output→L[ℝ]Target,‖actual y‖≤U₀ →
    ∀ N:NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric:Fibre≃L[ℝ]StrongDual ℝ Fibre,FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖fderiv ℝ N.row y‖≤firstCost →
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ B₁ N.row lo ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.row hi ∧
    WeightedJetBound I ⟨β,bp⟩ B₁ N.frame fr := by
  classical
  intro I
  let P:=max L₀ 1
  have hP:0≤P:=zero_le_one.trans (le_max_right _ _)
  obtain ⟨p₁,hp₁,lowJet⟩ := exists_frozen_material_row_budget
    (p₁:=criticalDim n) (q₁:=qFrame) tensor 1 a₀ P hα₀ hP
  obtain ⟨pJ,hpJ,highJet⟩ := exists_frozen_material_row_budget
    (p₁:=criticalDim n) (q₁:=qFrame) tensor I a₀ P hα₀ hP
  obtain ⟨cJ,_,frameJ⟩:=exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame I a₀ P hα₀ hP
  let H := |μ⁻¹| * P
  have hH : 0 ≤ H := mul_nonneg (abs_nonneg _) hP
  let r₁ := late_affine_column_price tensor qFrame 1 U₀ p₁ H
  let rJ := late_affine_column_price tensor qFrame I U₀ pJ H
  let Λ:=(firstCost+r₁)*K
  let rowFee (d:ℕ) (r:ℝ):ℝ:=1+(1+((d:ℝ)+1)*Λ)*r
  refine ⟨rowFee 1 r₁,rowFee I rJ,rowFee I (U₀*cJ),?_⟩
  intro block stage order grade centers s₀ small g₁ F state lowCheck
    source β bp bu native σ current demand pair Fbar i Ω B₁ opened sub e
    obs y hy window actual column N affine metric inverse firstAt
  let G₁ := Fbar ∘ (e.symm:Pnt→M)
  let ref:=fun z=>(firstJetNormal (fderiv ℝ G₁ z)).starProjection.comp (actual y)
  let rawRow:=physicalMaterialShapeRow tensor σ G₁ ref (fun _=>ContinuousLinearMap.id ℝ Output)
  let one:Rad₁:=⟨1,zero_lt_one⟩
  let scale:Rad₁:=⟨β,bp⟩
  let target₁:=Fbar ∘ (e.symm:Pnt→M)
  let offset:=(s₀:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  let fn:=nativePosition (Fbar ∘ ((atlas.chart i).symm:Pnt→M)) (centers i) s₀
  have centered:(fun z=>(s₀:ℝ)⁻¹ • target₁ z-offset)=fn:=by
    funext z
    exact (smul_sub (s₀:ℝ)⁻¹ _ _).symm
  have obsAll:Ω⊆atlas.observationSet centers s₀ i:=fun _ hx=>(obs hx).1
  have obsTarget:Ω⊆e.target:=fun _ hx=>(obs hx).2
  have Ipos:1≤I:=le_max_left _ _
  have lowSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source 1 (by omega) one le_rfl (Or.inl le_rfl) i Ω obsAll
  have highSource:=normalized_native_shape_budget_at_source_order atlas centers s₀ small block g₁ F μ L₀ a₀
    lowCheck stage state order source I grade scale bu (Or.inr le_rfl) i Ω obsAll
  have cls:∀ z∈Ω,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=lowSource.1
  have clsB:∀ z∈B₁,fderiv ℝ fn z∈FirstJetClass.firstJets L₀ a₀:=fun z hz=>cls z (sub hz)
  have slopes₁:WeightedJetBound 1 one B₁ (fderiv ℝ fn) P:=
    ⟨lowSource.2.1.1,fun k kh z hz=>lowSource.2.1.2 k kh z (sub hz)⟩
  have slopesJ:WeightedJetBound I scale B₁ (fderiv ℝ fn) P:=
    ⟨highSource.2.1.1,fun k kh z hz=>highSource.2.1.2 k kh z (sub hz)⟩
  have nativeFacts:=source.native_source small
  have reg:ContDiffOn ℝ ∞ target₁ Ω:=
    (prepaid_physical_chart_immersion Fbar nativeFacts.1 nativeFacts.2.1 e (native.maximal i)).1.mono obsTarget
  have normReg:ContDiffOn ℝ ∞ fn Ω:=by
    rw [←centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj:∀z∈Ω,Injective (fderiv ℝ fn z):=by
    intro z hz u v heq
    by_contra hne
    have h: a₀*‖u-v‖≤‖fderiv ℝ fn z (u-v)‖:=(cls z hz).2 _
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos hα₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let normRef:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
  let id₀:=fun _:Pnt=>ContinuousLinearMap.id ℝ Output
  let normRow:=physicalMaterialShapeRow tensor μ fn normRef id₀
  have smoothRef:ContDiffOn ℝ ∞ normRef Ω:=
    (prepaid_normal_projector_smooth fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm:ContDiffOn ℝ ∞ normRow Ω:=prepaid_physical_shape_row_smooth tensor μ fn opened normReg normRef
    smoothRef (fun z _ v=>(firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned:=prepaid_scaled_terminal_shape_reading tensor opened target₁ fn reg s₀ s₀.property μ offset
    (fun z=>congrFun centered.symm z) normRef id₀
  have sameRow:EqOn normRow rawRow Ω:=by
    intro z hz
    obtain ⟨same,read⟩:=aligned z hz
    have here:PhysicalRowReading tensor σ target₁ ref id₀ normRow z:=by
      intro u w
      have h:=read u w
      change normRow z (tensor.symm (symmetricSquareProduct Pnt u w))=
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ Output)).adjoint
          (nativeSecondFormArray target₁ z u w) at h
      change normRow z (tensor.symm (symmetricSquareProduct Pnt u w))=
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray target₁ z u w)
      simpa only [normRef,ref,G₁,target₁,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩:=affine
  let mat:=fun z:Pnt=>ContinuousLinearMap.id ℝ Output+change (z-y)
  have rowEq:EqOn N.row (fun z=>(mat z).comp (normRow z)) Ω:=by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z)=(mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn:EqOn N.frame (fun z=>(normRef z).comp (mat z).adjoint) Ω:=by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint=(normRef z).comp (mat z).adjoint
    have plane:firstJetNormal (fderiv ℝ fn z)=firstJetNormal (fderiv ℝ target₁ z):=(aligned z hz).1
    simp only [normRef,ref,G₁,target₁,plane]
  have N0:N.row y=normRow y:=by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq (sub hy)
  have lower (z:Pnt) (hz:z∈B₁) (v:Pnt):a₀*‖v‖≤‖fderiv ℝ fn z v‖:=(clsB z hz).2 v
  have ball₁:B₁⊆Metric.closedBall y 1:=window.trans (Metric.closedBall_subset_closedBall bu)
  have bounds₁ : WeightedJetBound 1 one B₁ normRow r₁ :=
    (lowJet one Ω B₁ opened sub fn normReg inj lower slopes₁ μ H hH
      (fun k hk z hz => lowSource.2.2 k hk z (sub hz)) (actual y) U₀ column).2
  have boundsJ : WeightedJetBound I scale B₁ normRow rJ :=
    (highJet scale Ω B₁ opened sub fn normReg inj lower slopesJ μ H hH
      (fun k hk z hz => highSource.2.2 k hk z (sub hz)) (actual y) U₀ column).2
  have calibrated:‖change‖≤Λ:=by
    have jets: fderiv ℝ (fun z=>(mat z).comp (normRow z)) y=fderiv ℝ N.row y:=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds (sub hy))).fderiv_eq.symm
    have p:=weighted_affine_slope_from_measured_jet (M₀:=firstCost) (K:=K) (R:=r₁) metric normRow N.row y change opened smoothNorm
      one 1 hy sub ball₁ bounds₁ (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ:(scale:ℝ)*‖change‖≤Λ:=
    (mul_le_of_le_one_left (norm_nonneg change) bu).trans calibrated
  have slope₁:(one:ℝ)*‖change‖≤Λ:=by simpa only [one,one_mul] using calibrated
  have frJ:=frameJ scale Ω B₁ opened sub fn normReg inj lower slopesJ (actual y) U₀ column y window change Λ slopeJ
  have ro₁:=weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ:=weighted_affine_output_row normRow y change opened smoothNorm scale I sub window boundsJ slopeJ
  exact ⟨prepaid_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

/-- Pay the same three affine readings on each movable tail slot.
The auxiliary raw price may depend on μ, but the displayed row, frame
and derivative prices do not: only the still-free late ceiling absorbs
this dependence. No finite old jet order or new installation is used. -/
theorem FundedPolarChartCover.registered_late_affine_readings
    [T2Space M] [CompactSpace M] [BoundarylessManifold IM M]
    {q : ℕ} {Z : Type*} {collars : PrefixChartCollars atlas q} {patch : Z → Set M}
    (rooms : FundedPolarChartCover atlas collars patch)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Pnt)
    (stage J : ℕ) (ord : 1 ≤ J) (L α μ U A B K b η : ℝ)
    (hα : 0 < α) (hu : 0 ≤ U) (hf : 0 ≤ B) (hk : 0 ≤ K) (hb : 0 < b) (hη : 0 < η) :
    ∃ entry > (0:ℝ), ∀ (block : ℕ → TransferBlock) (order : ℕ), J+514 ≤ order →
    ∀ (c : Idx → Pnt) (s : Rad₁) (small : (s:ℝ) ≤ 1),
    ∀ (g : Reference.Draft.Metric n M) (F : M → Target) (state : State) (check : ℝ),
    PhysicalCorrectionOrderAt atlas c s block g F μ L α check stage order state →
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
    ∀ y : Pnt, c i + (s:ℝ) • y ∈ Metric.ball (atlas.chart i a) (rooms.radius a/8) →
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
  obtain ⟨lo,hi,fr,pay⟩ :=
    late_affine_correction_table (atlas:=atlas) (qFrame:=qFrame) tensor (J+513)
      α L μ U B K hα hu hf hk
  obtain ⟨gap,hgap,collar⟩ := rooms.native_interpolation_collars
  obtain ⟨entry,hentry,flight⟩ :=
    registered_single_flight (atlas:=atlas) J stage lo hi fr b η gap hb hη hgap
  refine ⟨entry,hentry,?_⟩
  intro block order enough c s small g F state check source std exponent entered
    β native σ current demand pair Fbar a live i e y marked actual N actualCap frameCap
    affine metric inverse atRow atFirst par x floorX t V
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
  obtain ⟨first,high,frame⟩ := pay block stage order (by omega) c s small g F
    state check source bw bu i O O Metric.isOpen_ball Subset.rfl inside
    y hy fits actual actualCap N affine metric inverse atFirst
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

#print axioms FundedPolarChartCover.registered_late_affine_readings

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
