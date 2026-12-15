import CriticalEmbedding.Coefficients.NativeRegisteredFlightWindows
import CriticalEmbedding.Coefficients.NativeRegisteredAffineSlopes
import CriticalEmbedding.Coefficients.NativeRegisteredCalibration
import CriticalEmbedding.Coefficients.NativeRegisteredRelativeFrame

/-!
# Calibrated charts on the actual interpolated flight

The row and frame prices are purchased before the physical state. The
512-moment estimate is evaluated on its original observation collar.
At the prescribed flight radius the complete row pair stays in the same
nominal neighborhood. This proves the full-rank domain condition and
activates the forcing of the chart constructed from that measurement.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold MeasureTheory Module Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators InnerProductSpace TensorProduct

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.TerminalMetricBudget Installation.NativeAccelerationJets
open CriticalEmbedding.NewBatch09 CriticalEmbedding.SignedPencils.P04
open Installation.FirstJetClass Installation.PolarGap GlobalEmbedding.NormalPolar
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation GlobalEmbedding.Upgrade

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) interpolatedFormSeminorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

private local instance (priority := 2300) interpolatedDualNorm {d : ℕ} :
    NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) interpolatedDualSpace {d : ℕ} :
    NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] ℝ) := inferInstance

private local instance (priority := 2300) interpolatedChartFormNorm {d : ℕ} :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E d)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) interpolatedChartFormSpace {d : ℕ} :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E d)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] ℝ))

private theorem interpolated_pair_near {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (row : X → Y) (jet : X → Z) (y : X) (nominal : Y × Z) (δ η : ℝ)
    (small : η ≤ δ/2) (center : _root_.dist (row y,jet y) nominal < δ/2)
    (E : Set X) (rowMotion : ∀ z ∈ E, ‖row z-row y‖ ≤ η)
    (jetMotion : ∀ z ∈ E, ‖jet z-jet y‖ ≤ η) :
    ∀ z ∈ E, _root_.dist (row z,jet z) nominal < δ := by
  intro z hz
  have movement : _root_.dist (row z,jet z) (row y,jet y) ≤ η := by
    change max (_root_.dist (row z) (row y)) (_root_.dist (jet z) (jet y)) ≤ η
    rw [dist_eq_norm,dist_eq_norm]
    exact max_le (rowMotion z hz) (jetMotion z hz)
  have triangle := dist_triangle (row z,jet z) (row y,jet y) nominal
  linarith only [triangle,movement,center,small]

private theorem interpolated_cost_mono {n J : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Scale} {O : Set (CriticalEmbedding.E n)} {f : CriticalEmbedding.E n → Y}
    {A B : ℝ} (paid : WeightedJetBound J v O f A) (less : A ≤ B) :
    WeightedJetBound J v O f B :=
  ⟨paid.1.trans less,fun k hk z hz ↦ (paid.2 k hk z hz).trans less⟩

variable {n qFrame : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  [Fintype idx] {atlas : BufferedScalarAtlas idx n M}
  {count : ℕ} {patchIndex : Type*} {patch : patchIndex → Set M}
  {U : PrefixChartCollars atlas count}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

open scoped ComplexOrder MatrixOrder in
/-- The chart is constructed from the measured physical row. Its full-rank
domain, forcing, and all three spatial prices use the same measurement and
the same smoothing pair. No radius obtained after choosing that chart is used. -/
theorem FundedPolarChartCover.registered_interpolated_chart
    (rooms : FundedPolarChartCover atlas U patch)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (g : Reference.Draft.Metric n M)
    (r J : ℕ) (order : 1 ≤ J)
    (a P valueCost firstCost K low high limit δread : ℝ)
    (ha : 0 < a) (hP : 0 ≤ P) (hfirst : 0 ≤ firstCost) (hK : 0 ≤ K)
    (hlow : 0 ≤ low) (hhigh : 0 ≤ high) (hlimit : 0 < limit) (hδ : 0 < δread) :
    ∃ rowCost > (0:ℝ), rowCost = max (valueCost+δread/2) (firstCost+δread/2) ∧
    ∃ entry > (0:ℝ), entry ≤ 1 ∧
    ∀ (B : PhysicalTransferBlocks atlas) (c : idx → Model) (s : Scale) (unit : (s:ℝ) ≤ 1)
      (F : M → Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ L guard : ℝ) (physicalOrder : ℕ) (state : State),
      PhysicalIterationStandard atlas c s unit B.block g F ((s:ℝ)*μ) r state →
      PhysicalCorrectionOrderAt atlas c s B.block g F μ L a guard r physicalOrder state →
      (B.block r).ε = blockExponent r/2048 → state.amplitude ≤ entry →
    ∀ par : PhysicalFeedbackParameters n r,
      let t := 33*state.amplitude^(blockExponent r/2-blockExponent r/640)
      let w := state.width*state.amplitude^(B.block r).ε
      let u := w*state.amplitude^(blockExponent r/1024)
      ∃ wp : 0 < w, w ≤ 1 ∧ 0 < u ∧ 4*u ≤ w ∧
        0 < t ∧ 2*t ≤ u ∧ 2*t ≤ limit ∧
      ∀ point₀ ∈ rooms.centers, let i := rooms.chart point₀
        let point := fun v : Model ↦ c i+(s:ℝ) • v
        let native := TransferAtlas.ofBufferedScalarAtlas atlas c s unit
        let e := native.chart i
        let σ := (s:ℝ)*μ
        let current := installedPosition F state.position σ
        let demand := originalTransferDemand g current σ state.amplitude
        let pair := smoothedCorrectionPair (B.block r).grade w native.part native.chart
          native.cutoff state.position demand
        let Fbar := installedPosition F pair.1 σ
        let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        ∀ y : Model, point y ∈ Metric.ball (atlas.chart i point₀) (rooms.radius point₀/8) →
        Metric.closedBall y (4*u) ⊆ point ⁻¹' Metric.ball (atlas.chart i point₀) (rooms.radius point₀/4) ∧
        Metric.closedBall y (4*u) ⊆ atlas.observationSet c s i ∩ e.target ∧
        ∀ (original : Model → ObsOut →L[ℝ] Target)
          (strength : Model → ObsOut →L[ℝ] ObsOut),
        let moved := carrierTransportedFrame prior fn original
        let column := (moved y).comp (strength y)
        let measured := physicalMaterialShapeRow tensor μ fn moved strength
        let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
        let metric := (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
        let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp column
        let normRow := physicalMaterialShapeRow tensor μ fn normRef
          (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut)
        let O := Metric.ball y (4*u)
        (∀ z ∈ O, ∀ v : Model, a*‖v‖ ≤ ‖fderiv ℝ fn z v‖) →
        WeightedJetBound (J+513) ⟨w,wp⟩ O (fderiv ℝ fn) P →
        (∀ z ∈ O, ‖iteratedFDeriv ℝ 1 normRow z‖ ≤ low ∧
          ∀ k, 0 < k → k ≤ J+513 → (w:ℝ)^k*‖iteratedFDeriv ℝ k normRow z‖ ≤ high) →
        ‖column‖ ≤ 1 → ‖measured y‖ ≤ valueCost → ‖fderiv ℝ measured y‖ ≤ firstCost →
        ∀ nominal : (Fibre →L[ℝ] ObsOut) × (Model →L[ℝ] Fibre →L[ℝ] ObsOut),
        _root_.dist (measured y,fderiv ℝ measured y) nominal < δread/2 →
        (∀ row : Fibre →L[ℝ] ObsOut, ‖row-nominal.1‖ < δread →
          FullMetricRowJetPrice metric 1 K row) →
        ∀ (dim : finrank ℝ Target = finrank ℝ Model + finrank ℝ ObsOut)
          (coords : Basis (Fin n) ℝ Model) (angle : StrongDual ℝ Model)
          (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre),
        let phase := nativePhysicalPair tensor metric coords (measured y)
          (fderiv ℝ measured y) angle right left
        (phaseRowGram phase.1 phase.2).PosDef →
        ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
          AffineMeasuredShapeChart tensor Fbar e σ y (fun _ ↦ column) N ∧
          N.domain = e.target ∩ {z | Surjective (N.row z)} ∧
          N.stress = tensor ∧ N.metric = (fun _ ↦ metric) ∧
          N.row y = measured y ∧ fderiv ℝ N.row y = fderiv ℝ measured y ∧
          N.frame y = column ∧
          Metric.closedBall y (2*t) ⊆ atlas.observationSet c s i ∧
          Metric.closedBall y (2*t) ⊆ N.domain ∧
          EqOn N.forcing forcing (Metric.closedBall y t) ∧
          ContDiffOn ℝ ∞ forcing e.target ∧
          (∀ z ∈ Metric.closedBall y (2*t),
            _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) ∧
          (∀ z ∈ Metric.closedBall y (2*t), FullMetricRowJetPrice metric 1 K (N.row z)) ∧
          (∀ z ∈ Metric.closedBall y (2*t), ‖N.frame z‖ ≤ 2) ∧
          ∀ v : Scale, (v:ℝ) ≤ 2*t → ∀ Z ⊆ Metric.closedBall y (2*t),
            WeightedJetBound J v Z N.row rowCost ∧
            WeightedJetBound J v Z (fderiv ℝ N.row) rowCost ∧
            WeightedJetBound J v Z N.frame 2 := by
  obtain ⟨rowLow,positiveLow,rowHigh,positiveHigh,frameHigh,positiveFrame,buy⟩ :=
    registered_affine_table_prices (M:=M) (qFrame:=qFrame) tensor (J+513) a P valueCost firstCost K low high
      ha hP hfirst hK hlow hhigh
  let η := min 1 (δread/2)
  have positiveη : 0 < η := lt_min zero_lt_one (half_pos hδ)
  let rowCost := max (valueCost+δread/2) (firstCost+δread/2)
  have positiveCost : 0 < rowCost :=
    (add_pos_of_nonneg_of_pos hfirst (half_pos hδ)).trans_le (le_max_right _ _)
  obtain ⟨entry,positiveEntry,unitEntry,flight⟩ :=
    rooms.registered_double_flight (S:=Fibre) (q:=qFrame) g r J order rowLow rowHigh 0 frameHigh 0 limit η
      (by norm_num) positiveFrame.le hlimit positiveη
  refine ⟨rowCost,positiveCost,rfl,entry,positiveEntry,unitEntry,?_⟩
  intro B c s unit F smooth μ L guard physicalOrder state standard source exponent entered par t w u
  obtain ⟨_,wp,wu,up,four,_,tp,twice,cap,_,charts⟩ :=
    flight B c s unit F μ state standard exponent entered par
  refine ⟨wp,wu,up,four,tp,twice,cap,?_⟩
  intro point₀ member i point native e σ current demand pair Fbar prior fn y «near»
  obtain ⟨room,observed,fields⟩ := charts point₀ member y «near»
  refine ⟨room,observed,?_⟩
  intro original strength moved column measured forcing metric normRef normRow O
    lower slopes paid columnUnit value first nominal central reader dim coords angle right left phase gram
  have target : O ⊆ e.target := fun z hz ↦ (observed (Metric.ball_subset_closedBall hz)).2
  have yO : y ∈ O := Metric.mem_ball_self (by positivity)
  have hy : y ∈ e.target := target yO
  have window : O ⊆ Metric.closedBall y w := by
    intro z hz
    exact (le_of_lt (show _root_.dist z y < 4*u from hz)).trans four
  have rowNear : ‖measured y-nominal.1‖ < δread := by
    change max (_root_.dist (measured y) nominal.1)
      (_root_.dist (fderiv ℝ measured y) nominal.2) < δread/2 at central
    have nearRow := lt_of_le_of_lt (le_max_left _ _) central
    have firstNear : ‖measured y-nominal.1‖ < δread/2 := by
      simpa only [dist_eq_norm] using nearRow
    exact firstNear.trans (half_lt_self hδ)
  have centralInverse := reader (measured y) rowNear
  have onto : Surjective (measured y) := fun v ↦
    ⟨metricRowRightInverse metric (measured y) v,centralInverse.2.1 v⟩
  obtain ⟨N,domain,affine,atN,stress,metricEq,atRow,atFirst,atFrame,germ,
    forcingSmooth,smoothRow,smoothFrame,licensed⟩ :=
    registered_calibrated_pair tensor atlas c s unit B.block g F μ L a guard r physicalOrder state
      smooth source dim coords i y t tp original strength hy onto angle right left gram
  have facts := source.native_source unit
  obtain ⟨reg,imm⟩ := prepaid_physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)
  let G := Fbar ∘ (e.symm : Model → M)
  let offset := (s:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (c i))
  have centered (z : Model) : fn z = (s:ℝ)⁻¹ • G z-offset := smul_sub (s:ℝ)⁻¹ _ _
  have centralValue : ‖N.row y‖ ≤ valueCost := by rw [atRow]; exact value
  have centralFirst : ‖fderiv ℝ N.row y‖ ≤ firstCost := by rw [atFirst]; exact first
  have centralReader : FullMetricRowJetPrice metric 1 K (N.row y) := by
    rw [atRow]
    exact centralInverse
  obtain ⟨frameUnit,rowRegular,frameRegular,lowRows,highRows,highFrames⟩ :=
    buy s ⟨w,wp⟩ wu μ Fbar e fn offset y O Metric.isOpen_ball (convex_ball _ _)
      yO target window reg imm centered lower slopes (fun _ ↦ column) columnUnit paid N
      affine metric centralReader centralValue centralFirst
  have frameTable : WeightedJetBound (max 1 J) ⟨w,wp⟩ O N.frame frameHigh :=
    ⟨highFrames.1,fun k hk z hz ↦ highFrames.2 k (by omega) z hz⟩
  obtain ⟨rowMotion,jetMotion,frameMotion,prices⟩ :=
    fields N valueCost firstCost rowRegular frameRegular lowRows highRows frameTable
      centralValue centralFirst frameUnit
  let motion := min η (min limit ((1/8)/(1+|(0:ℝ)|)))
  have smallMotion : motion ≤ δread/2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have center : _root_.dist (N.row y,fderiv ℝ N.row y) nominal < δread/2 := by
    rw [atRow,atFirst]
    exact central
  have close := interpolated_pair_near N.row (fderiv ℝ N.row) y nominal δread motion
    smallMotion center (Metric.closedBall y (2*t)) rowMotion jetMotion
  have into : Metric.closedBall y (2*t) ⊆ O := by
    intro z hz
    have room : (2*t) < 4*u := lt_of_le_of_lt twice (by linarith only [up])
    exact (Metric.closedBall_subset_ball room) hz
  have inverse (z : Model) (hz : z ∈ Metric.closedBall y (2*t)) :
      FullMetricRowJetPrice metric 1 K (N.row z) := by
    apply reader
    have nearPair := close z hz
    change max (_root_.dist (N.row z) nominal.1)
      (_root_.dist (fderiv ℝ N.row z) nominal.2) < δread at nearPair
    simpa only [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) nearPair
  have full : Metric.closedBall y (2*t) ⊆ N.domain := by
    intro z hz
    rw [domain]
    refine ⟨target (into hz),?_⟩
    exact fun v ↦ ⟨metricRowRightInverse metric (N.row z) v,(inverse z hz).2.1 v⟩
  have frameBound (z : Model) (hz : z ∈ Metric.closedBall y (2*t)) : ‖N.frame z‖ ≤ 2 := by
    have triangle : ‖N.frame z‖ ≤ ‖N.frame z-N.frame y‖+‖N.frame y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (N.frame z-N.frame y) (N.frame y)
    have smallFrame : min 1 η ≤ (1:ℝ) := min_le_left _ _
    linarith only [triangle,frameMotion z hz,frameUnit,smallFrame]
  have observation : Metric.closedBall y (2*t) ⊆ atlas.observationSet c s i :=
    fun z hz ↦ (observed (Metric.ball_subset_closedBall (into hz))).1
  refine ⟨N,affine,domain,stress,metricEq,atRow,atFirst,atFrame,observation,full,
    (fun z hz ↦ (licensed full z hz).eq_of_nhds),forcingSmooth,close,inverse,frameBound,?_⟩
  intro v short Z sub
  obtain ⟨rowPrice,jetPrice,framePrice⟩ := prices v short Z sub
  have rowCostBound : valueCost+motion ≤ rowCost :=
    (add_le_add le_rfl smallMotion).trans (le_max_left _ _)
  have jetCostBound : firstCost+motion ≤ rowCost :=
    (add_le_add le_rfl smallMotion).trans (le_max_right _ _)
  exact ⟨interpolated_cost_mono rowPrice rowCostBound,
    interpolated_cost_mono jetPrice jetCostBound,
    interpolated_cost_mono framePrice (by linarith only [min_le_left (1:ℝ) η])⟩

/-- A constant rescaling of the physical coordinates preserves the frozen
row at the calibration center. The comparison uses the very same column. -/
theorem registered_normalized_affine_center
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (s : Scale) (μ : ℝ) (Fbar : M → Target) (e : OpenPartialHomeomorph M Model)
    (fn : Model → Target) (offset : Target) (y : Model) (hy : y ∈ e.target)
    (smooth : ContDiffOn ℝ ∞ (Fbar ∘ (e.symm : Model → M)) e.target)
    (centered : ∀ z, fn z = (s:ℝ)⁻¹ • (Fbar ∘ (e.symm : Model → M)) z-offset)
    (column : ObsOut →L[ℝ] Target)
    (N : NormalMeanChart Fibre qFrame Fbar e ((s:ℝ)*μ))
    (affine : AffineMeasuredShapeChart tensor Fbar e ((s:ℝ)*μ) y (fun _ ↦ column) N) :
    let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp column
    let normRow := physicalMaterialShapeRow tensor μ fn normRef
      (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut)
    normRow y = N.row y := by
  intro normRef normRow
  let G := Fbar ∘ (e.symm : Model → M)
  let ref := fun z ↦ (firstJetNormal (fderiv ℝ G z)).starProjection.comp column
  let id₀ := fun _ : Model ↦ ContinuousLinearMap.id ℝ ObsOut
  let rawRow := physicalMaterialShapeRow tensor ((s:ℝ)*μ) G ref id₀
  have aligned := prepaid_scaled_terminal_shape_reading tensor e.open_target G fn smooth
    s s.property μ offset centered normRef id₀
  have here : PhysicalRowReading tensor ((s:ℝ)*μ) G ref id₀ normRow y := by
    intro v w
    have h := (aligned y hy).2 v w
    have plane := (aligned y hy).1
    change normRow y (tensor.symm (symmetricSquareProduct Model v w)) =
      ((s:ℝ)*μ)⁻¹ • (((normRef y).comp (id₀ y)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
        (nativeSecondFormArray G y v w) at h
    change normRow y (tensor.symm (symmetricSquareProduct Model v w)) =
      ((s:ℝ)*μ)⁻¹ • ((ref y).comp (id₀ y)).adjoint (nativeSecondFormArray G y v w)
    simpa only [normRef,ref,id₀,ContinuousLinearMap.comp_id,plane] using h
  have same : normRow y = rawRow y :=
    here.eq_material (smooth.contDiffAt (e.open_target.mem_nhds hy))
  obtain ⟨change,field,_⟩ := affine
  have atY : N.row y = rawRow y := by
    have h := congrFun field y
    simpa only [sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using h
  exact same.trans atY.symm

/-- The closed-flight lower bound follows from the already calibrated row.
Its fixed center price and the nominal right inverse determine the loss;
the later points use the same affine change and the same projected column. -/
theorem registered_interpolated_frame_lower
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (s : Scale) (μ : ℝ) (Fbar : M → Target) (e : OpenPartialHomeomorph M Model)
    (fn : Model → Target) (offset : Target) (y : Model) {O : Set Model}
    (opened : IsOpen O) (inside : O ⊆ e.target)
    {a P d value low held K : ℝ} (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ d)
    (unit : d ≤ 1) (short : d ≤ a/(4*P)) (sub : Metric.closedBall y d ⊆ O)
    (positiveValue : 0 < value) (hlow : 0 ≤ low) (hheld : 0 < held) (hK : 0 < K) :
    let G := Fbar ∘ (e.symm : Model → M)
    ContDiffOn ℝ ∞ G e.target → (∀ z, fn z = (s:ℝ)⁻¹ • G z-offset) →
    (∀ z ∈ O, ∀ v : Model, a*‖v‖ ≤ ‖fderiv ℝ fn z v‖) →
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ O (fderiv ℝ fn) P →
    ∀ column : ObsOut →L[ℝ] Target, (∀ v, held⁻¹*‖v‖ ≤ ‖column v‖) →
    let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp column
    let normRow := physicalMaterialShapeRow tensor μ fn normRef
      (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut)
    (∀ z ∈ Metric.closedBall y d, ‖fderiv ℝ normRow z‖ ≤ low) →
    ∀ N : NormalMeanChart Fibre qFrame Fbar e ((s:ℝ)*μ),
      AffineMeasuredShapeChart tensor Fbar e ((s:ℝ)*μ) y (fun _ ↦ column) N →
      N.frame y = column → ‖N.row y‖ ≤ value →
    ∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre,
      (∀ z ∈ Metric.closedBall y d, FullMetricRowJetPrice metric 1 K (N.row z)) →
      ∀ z ∈ Metric.closedBall y d,
        ∀ v, (2*held*(value+low)*K)⁻¹*‖v‖ ≤ ‖N.frame z v‖ := by
  intro G smooth centered lower slopes column floor normRef normRow first N affine atFrame atRow
    metric inverse
  have hy : y ∈ e.target := inside (sub (Metric.mem_closedBall_self hd))
  have same : normRow y = N.row y :=
    registered_normalized_affine_center tensor s μ Fbar e fn offset y hy smooth centered column N affine
  have centerPrice : ‖normRow y‖ ≤ value := by rw [same]; exact atRow
  have all := registered_affine_frame_window tensor s μ Fbar e fn offset y opened inside
    ha hP hd unit short sub positiveValue hlow hheld hK smooth centered lower slopes
    column floor centerPrice first N affine atFrame metric inverse
  exact fun z hz ↦ (all z hz).2

#print axioms FundedPolarChartCover.registered_interpolated_chart
#print axioms registered_normalized_affine_center
#print axioms registered_interpolated_frame_lower

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
