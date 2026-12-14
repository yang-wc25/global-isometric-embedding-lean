import CriticalEmbedding.Coefficients.NativePrepaidAffineRows
import CriticalEmbedding.Coefficients.NativePrepaidFlight
import CriticalEmbedding.Feedback.NormalPriceRows

/-!
# Pay a prescribed material stage before the terminal slope

The four affine row and frame prices precede H and the terminal slope.
Use them in the actual spatial-flight purchase before selecting the
amplitude. The later state keeps the original row, frame, reference,
chart, metric, and measured centre prices throughout the argument.
-/

noncomputable section
open Set Function Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Convergence Convergence.Smoothing Installation
open Correction.Phase1 CriticalEmbedding.NewBatch09
open IsManifold

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) materialFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))
set_option backward.isDefEq.respectTransparency false

private theorem prepaid_restrict_weighted_jet_bound
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {small large : Installation.FiniteInstallationFamily.Scale}
    {S T : Set X} {f : X → V} {B C : ℝ}
    (fit : (small : ℝ) ≤ large) (inside : S ⊆ T)
    (h : WeightedJetBound J large T f B) (price : B ≤ C) :
    WeightedJetBound J small S f C := by
  refine ⟨h.1.trans price, ?_⟩
  intro k hk x hx
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ small.property.le fit k) (norm_nonneg _)).trans
    ((h.2 k hk x (inside hx)).trans price)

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

private theorem prepaid_chart_immersion (F : M → Target)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Target) F x))
    (e : OpenPartialHomeomorph M Model) (he : e ∈ IsManifold.maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ (e.symm : Model → M)) e.target ∧
      ∀ z ∈ e.target, Injective (fderiv ℝ (F ∘ (e.symm : Model → M)) z) := by
  refine ⟨fun z hz => (((smooth (e.symm z)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt, ?_⟩
  intro z hz
  have chart : e.MDifferentiable IM IM :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have inv : Injective (inverseChartTangent e z) :=
    (chart.symm.mfderiv_injective hz).comp (tangentSpaceCastModel IM z).symm.injective
  intro v w eq
  rw [fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) w] at eq
  exact inv ((imm (e.symm z))
    ((tangentSpaceCastModel 𝓘(ℝ,Target) (F (e.symm z))).injective eq))

/-- The amplitude threshold is chosen before the actual terminal slope;
only the upper bound for that slope may depend on the zeroth reference curvature. -/
theorem FundedPolarChartCover.prepaid_integral_stage_normal_readings
    (stage m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ entry>0, entry≤1 ∧ ∀ H:ℝ, 0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block stage).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:idx→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ), 0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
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
      (∀ z∈atlas.observationSet centers width i, ∀ k≤max 1 (J+513),
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
          (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width) z‖ ≤
          bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→ObsOut→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ metric:Vg≃L[ℝ]StrongDual ℝ Vg,
      FullMetricRowJetPrice metric 1 K (N.row y) →
      ‖N.row y‖≤R → ‖fderiv ℝ N.row y‖≤R →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ) ≤ 2*t → ∀ T ⊆ Metric.ball y t,
      WeightedJetBound J v T N.row (R+η) ∧
      WeightedJetBound J v T (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v T N.frame 2 := by
  obtain ⟨r₁,_,r₂,_,f₁,hf₁,f₂,hf₂,Λ,_,chooseAmplitude⟩ :=
    initial_elected_affine_row_frame_prices (atlas:=atlas) (tensor:=j₀) (qFrame:=qFrame)
      m₀ (J+513) a₀ L₀ bill low 1 (max R 0) (max R 0) (max K 0)
      hα hb hl zero_le_one (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨entry,ep,eu,flight⟩ := rooms.integral_gaussian_flight_threshold (g:=g)
    stage J r₁ r₂ f₁ f₂ K limit η b hf₁.le hf₂.le limitPos etaPos bPos
  refine ⟨entry,ep,eu,?_⟩
  intro H hH
  obtain ⟨maxμ,hmaxμ,pay⟩ := chooseAmplitude H hH
  refine ⟨maxμ,hmaxμ,?_⟩
  intro blocks aux order gradeEq enough centers width small μ μpos μpaid F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner curvature N affine par z₀ sampled t metric atInverse row derivative v fit T sub
  obtain ⟨actual,aff,eq,upper⟩ := affine
  have positive : 0 < t := mul_pos bPos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _))
  have inv : FullMetricRowJetPrice metric 1 (max K 0) (N.row y) :=
    ⟨atInverse.1,atInverse.2.1,atInverse.2.2.1.trans (le_max_left _ _),
      fun k hk => (atInverse.2.2.2 k hk).trans (le_max_left _ _)⟩
  obtain ⟨βpos,βone,upos,uβ,_,_,_,_,moments,_⟩:=
    native_flight_interpolation_window standard exponent par z₀ sampled.floor
  obtain ⟨_,four,betaAtlas,test⟩:=flight blocks centers width small F μ state standard exponent used
  obtain ⟨tpos,du,_,rowCost,_,frameCost,charts⟩:=test par z₀ sampled
  have hd:0<2*t:=mul_pos (by norm_num : 0<(2:ℝ)) tpos
  obtain ⟨collar,obs⟩:=charts a ha y inner
  let O:=Metric.ball y (4*u)
  have target:O⊆atlas.observationSet centers width i∩e.target:=Metric.ball_subset_closedBall.trans obs
  have atO:y∈O:=Metric.mem_ball_self (by linarith only [upos])
  have box:O⊆Metric.closedBall y β:=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall four)
  obtain ⟨_,lowFee,highFee,_,frameFee⟩ :=
    pay (materialObservationBlocks blocks.block aux) stage order gradeEq enough centers width small
      μ μpos μpaid g F smoothF state lowCheck source lowPaid βpos βone betaAtlas
      i O O Metric.isOpen_ball Subset.rfl (convex_ball y (4*u)) target
      (fun z hz k hk => curvature z (target hz).1 k hk)
      y atO box actual (eq ▸ upper) N aff metric inv
      (row.trans (le_max_left _ _)) (derivative.trans (le_max_left _ _))
  obtain ⟨smooth,imm⟩:=prepaid_chart_immersion Fbar (source.native_source small).1
    (source.native_source small).2.1 e (native.maximal i)
  have rowSmooth:ContDiffOn ℝ ∞ N.row O:=
    (AffineMeasuredShapeChart.row_smooth_of_immersion j₀ Fbar e σ y actual N aff smooth imm).mono
      (fun z hz=>(target hz).2)
  have frameSmooth:ContDiffOn ℝ ∞ N.frame O:=
    (AffineMeasuredShapeChart.frame_smooth_of_immersion j₀ Fbar e σ y actual N aff smooth imm).mono
      (fun z hz=>(target hz).2)
  let motion:=min η (min limit ((1/8)/(1+|K|)))
  have positiveMotion:0<motion:=lt_min etaPos (lt_min limitPos
    (div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg K))))
  obtain ⟨_,_,_,rows,jets,frames⟩ :=
    first_flight_spatial_fields N.row N.frame y J ord ⟨β,βpos⟩ ⟨u,upos⟩ ⟨2*t,hd⟩
      du uβ moments r₁ r₂ f₂ R R motion (min 1 η) positiveMotion (lt_min zero_lt_one etaPos)
      rowSmooth frameSmooth lowFee ⟨highFee.1,fun k hk=>highFee.2 k (by omega)⟩
      ⟨frameFee.1,fun k hk=>frameFee.2 k (by omega)⟩ row derivative upper rowCost frameCost
  have inside : T ⊆ Metric.closedBall y (2*t) :=
    sub.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith only [positive])))
  exact ⟨prepaid_restrict_weighted_jet_bound fit inside rows (add_le_add le_rfl (min_le_left _ _)),
    prepaid_restrict_weighted_jet_bound fit inside jets (add_le_add le_rfl (min_le_left _ _)),
    prepaid_restrict_weighted_jet_bound fit inside frames (by linarith only [min_le_left (1:ℝ) η])⟩


/-- The earlier whole-window interface is a specialization of the
center-only purchase; it is not used to construct the high-order table. -/
theorem FundedPolarChartCover.prepaid_integral_stage_normal_prices
    {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (stage m₀ J:ℕ) (ord:1≤J) (L₀ a₀ bill low R K limit η b:ℝ)
    (hα:0<a₀) (hb:0≤bill) (hl:0≤low)
    (limitPos:0<limit) (etaPos:0<η) (bPos:0<b) :
    ∃ entry>0, entry≤1 ∧ ∀ H:ℝ, 0≤H → ∃ maxμ>0,
    ∀ (blocks:PhysicalTransferBlocks atlas) (aux:ℕ→TransferBlock) (order:ℕ),
    (blocks.block stage).grade=m₀ → max 1 (J+513)+1≤order →
    ∀ (centers:idx→Model) (width:Installation.FiniteInstallationFamily.Scale) (small:(width:ℝ)≤1) (μ:ℝ), 0<μ → μ≤maxμ →
    ∀ F:M→Target,ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (state:State) (lowCheck:ℝ),
    PhysicalCorrectionOrderAt atlas centers width (materialObservationBlocks blocks.block aux) g F μ L₀ a₀ lowCheck stage order state →
    ‖state.low atlas centers width‖≤low →
    PhysicalIterationStandard atlas centers width small blocks.block g F ((width:ℝ)*μ) stage state →
    (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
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
      (∀ z∈atlas.observationSet centers width i, ∀ k≤max 1 (J+513),
        ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
          (F ∘ ((atlas.chart i).symm:Model→M)) (centers i) width) z‖ ≤
          bill+1+(if k=0 then H else 1)) →
      ∀ (N:NormalMeanChart Vg qFrame Fbar e σ),
      (∃ actual:Model→ObsOut→L[ℝ]Target,
        AffineMeasuredShapeChart j₀ Fbar e σ y actual N ∧
        N.frame y=actual y ∧ ‖N.frame y‖≤1) →
      ∀ (par:PhysicalFeedbackParameters n stage) (z₀:ℝ), sampledFeedbackBand true par z₀ →
      let t:=b*Real.sqrt (state.amplitude^z₀)
      ∀ (metric:Vg≃L[ℝ]StrongDual ℝ Vg) (base:ℕ) (Z:Set Model),
      Z=Metric.ball y t → PurchasedNormalRowBounds N metric base Z t R K →
      ∀ (v:{s:ℝ // 0<s}), (v:ℝ) ≤ 2*t → ∀ T ⊆ Z,
      WeightedJetBound J v T N.row (R+η) ∧
      WeightedJetBound J v T (fderiv ℝ N.row) (R+η) ∧ WeightedJetBound J v T N.frame 2 := by
  obtain ⟨entry,ep,eu,choose⟩ := rooms.prepaid_integral_stage_normal_readings (j₀:=j₀) (g:=g)
    stage m₀ J ord L₀ a₀ bill low R K limit η b hα hb hl limitPos etaPos bPos
  refine ⟨entry,ep,eu,?_⟩
  intro H hH
  obtain ⟨maxμ,hmaxμ,pay⟩ := choose H hH
  refine ⟨maxμ,hmaxμ,?_⟩
  intro blocks aux order gradeEq enough centers width small μ μpos μpaid F smoothF state lowCheck
    source lowPaid standard exponent used β u native σ current demand pair Fbar a ha i e point
    y inner curvature N affine par z₀ sampled t metric base Z window paid v fit T sub
  have positive : 0 < t := mul_pos bPos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _))
  have atY : y ∈ Z := by rw [window]; exact Metric.mem_ball_self positive
  have inverse : FullMetricRowJetPrice metric 1 K (N.row y) := by
    have old := paid.1 y atY
    exact ⟨old.1,old.2.1,old.2.2.1,fun k hk => old.2.2.2 k (by omega)⟩
  obtain ⟨r₀,d₀,_⟩ := paid.2 v fit Z Subset.rfl
  have row : ‖N.row y‖ ≤ R := by simpa using r₀.2 0 (Nat.zero_le _) y atY
  have derivative : ‖fderiv ℝ N.row y‖ ≤ R := by simpa using d₀.2 0 (Nat.zero_le _) y atY
  have inside : T ⊆ Metric.ball y t := sub.trans (by rw [window])
  exact pay blocks aux order gradeEq enough centers width small μ μpos μpaid F smoothF state lowCheck
    source lowPaid standard exponent used a ha y inner curvature N affine par z₀ sampled
    metric inverse row derivative v fit T inside


#print axioms FundedPolarChartCover.prepaid_integral_stage_normal_readings
#print axioms FundedPolarChartCover.prepaid_integral_stage_normal_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
