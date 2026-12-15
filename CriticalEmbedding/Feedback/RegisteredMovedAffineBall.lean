import CriticalEmbedding.Feedback.RegisteredAffineFailure

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators Topology
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open _root_.CriticalEmbedding.Reference
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 10000

@[reducible] private local instance registeredConnectionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredConnectionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ V)
  (ag : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry ag)

universe uReg
open Function CriticalEmbedding.Phase1 GlobalEmbedding.NormalPolar
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06
open Installation.DonorGramJets Installation.PulseStageMetricBudget
variable {qFrame : ℕ} {slotCount : ℕ} {ChartIndex : Type*}
  {original : PrefixChartCollars ag slotCount} {patch : ChartIndex → Set M}
  (rooms : FundedPolarChartCover ag original patch)
local notation "Pnt" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Output" => CriticalEmbedding.E qFrame

private theorem registered_speed_norm {V : Type*} [NormedAddCommGroup V]
    (f : V) (d : ℝ) (speed : dist 0 f < d) : ‖f‖ < d := by
  rwa [dist_zero_left] at speed

/-- The guard controlling the movement of the physical operator is
purchased before the block book or the installed graph.  The only
closeness estimate here is on the unsmoothed, actual installed sheet.
The derivative may be certified by the nominal fast reserve, or by
a signed sheet of the measured pair. -/
theorem registered_affine_chart_from_installed_jet
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) (g : Reference.Draft.Metric n M) :
    ∃ K > (0:ℝ), ∃ cap > (0:ℝ), cap ≤ 1 ∧ ∀ (observer : ℕ → ℕ) (b η : ℝ)
      {d : ℕ} {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
      (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) qFrame)
      (blocks : PhysicalTransferBlocks ag) (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1)
      (F : M → Target) (stage order : ℕ) (state : State)
      (low α guard : ℝ) (hg : 0 < guard), guard ≤ cap →
    ∀ (budget paid₀ : ℕ → ℝ) (paidPos : ∀ r, 0 < paid₀ r) (seven : 7 ≤ n)
      (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb db : ℝ) (shapeOrder : ℕ)
      (early fixed : ℝ), 0 < w.μ → w.μ ≤ 1 →
      EmbeddedMetricStart (g:=g) (h₇:=seven) (blocks:=blocks)
        (analytic:=paid₀) (hα:=paidPos) (guard:=guard) (hg:=hg) mark cb db F s w.μ →
      ConnectionSplitRows ag shapeOrder early fixed F s w.μ → 1 ≤ shapeOrder →
      state.amplitude ≤ finiteExitCap ag blocks budget guard hg stage →
      ‖state.low ag c s‖ ≤ guard →
      PhysicalCorrectionOrderAt ag c s blocks.block g F w.μ low α guard stage order state →
      RegisteredAffineBallAt (qFrame:=qFrame) j ag rooms observer 1 (δ/2+A) (δ/2+A) K b η
        blocks.block c s small g F w.μ stage state →
    let β := state.width*state.amplitude^(blocks.block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s small
    let σ := (s:ℝ)*w.μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ a ∈ rooms.centers, let i := rooms.chart a
    let e := native.chart i
    let f₀ := nativePosition (F ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let f₁ := nativePosition (Fbar ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow j w.μ f₁ moved strength
    let room := (fun z : Pnt => c i + (s:ℝ) • z) ⁻¹' Metric.ball (ag.chart i a) (rooms.radius a/8)
    let columns := physicalShapeColumns (terminalCarrierFrame w frame) strength
    let baseline := physicalMaterialShapeRow j w.μ f₀ (terminalCarrierFrame w frame) strength
    (∀ k z,z∈room → DifferentiableAt ℝ (columns k) z ∧ columns k z∈firstJetNormal (fderiv ℝ f₀ z) ∧
      ‖columns k z‖≤2 ∧ ‖fderiv ℝ (columns k) z‖≤2) →
    ∀ y∈room, Module.finrank ℝ Target=Module.finrank ℝ Pnt+Module.finrank ℝ Output →
      1 ≤ w.C →
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) →
      (∀ l:Fin qFrame, frame.kind l=.ordinary → 0≤frame.cutoff l y ∧ frame.cutoff l y≤1) →
      fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y →
    ∀ (old : S →L[ℝ] Output) (fast : Pnt →L[ℝ] S →L[ℝ] Output),
      ‖old‖ ≤ A → ‖fast‖ ≤ A →
      (∀ B : S →L[ℝ] Output, ‖B-old‖ ≤ δ → Surjective B) →
      DifferentiableAt ℝ baseline y →
      dist (physicalShapeJetAt baseline y) (old,fast) ≤ 3*δ/8 →
      (δ/2 ≤ ‖fast‖ ∨ fderiv ℝ field y ≠ 0) →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∀ force : Pnt → StrongDual ℝ S, ContDiffOn ℝ ∞ force e.target →
    ∃ (N : NormalMeanChart S qFrame Fbar e σ) (ht : 0<t), t≤1 ∧
      V ⊆ ag.observationSet c s i ∩ N.domain ∧
      N.domain=e.target ∩ {z | Surjective (N.row z)} ∧
      N.stress = j ∧ N.metric=(fun _=>metric) ∧
      N.row y = field y ∧ fderiv ℝ N.row y = fderiv ℝ field y ∧
      AffineMeasuredShapeChart j Fbar e σ y actual N ∧
      (∀ z∈Metric.closedBall y (t/2), N.forcing=ᶠ[𝓝 z] force) ∧
      (∀ z∈V, ∃ R : Output →L[ℝ] S, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.row (δ/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (δ/2+A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.frame (1+η) := by
  obtain ⟨K,hK,entrance⟩ := registered_affine_chart_at_failure (qFrame:=qFrame)
    j ag rooms metric positive A δ hδ
  obtain ⟨cap,positiveCap,oneCap,move⟩ :=
    ReachedShape.smoothed_material_shape_jet_window g ag qFrame j 2 (δ/8) (by positivity)
  refine ⟨K,hK,cap,positiveCap,oneCap,?_⟩
  intro observer b η d Reg La Do Co _ _ _ w frame blocks c s small F stage order state
    low α guard hg within budget paid₀ paidPos seven mark cb db shapeOrder early fixed
    hμ unit installed stamp orderPaid entered check source balls
    β native σ current demand pair Fbar a member i e f₀ f₁ moved strength actual field
    room columns baseline paidColumns y marked dim one image cut middle old fast bound₀ bound₁
    rank reg approx nz par x floorX t V force regular
  obtain ⟨gap,live,collar⟩ := rooms.native_interpolation_collars
  obtain ⟨openRoom,_,roomOK,around⟩ := collar a member c s small
  have inside : room ⊆ ag.observationSet c s i ∩ e.target := by
    intro z hz
    exact roomOK (around 0 live.le z hz (Metric.mem_closedBall_self le_rfl))
  have seen : room ⊆ ag.observationSet c s i := fun _ hz => (inside hz).1
  have visible : y∈e.target := (inside marked).2
  obtain ⟨_,_,_,elliptic,_,_⟩ := installed.2.2.2.2 c
  have baseJets (z : Pnt) (hz : z∈room) :
      ‖iteratedFDeriv ℝ 2 f₀ z‖≤2 ∧ ‖iteratedFDeriv ℝ 3 f₀ z‖≤2 := by
    obtain ⟨two,three⟩ := stamp.low orderPaid c i z (seen hz)
    exact ⟨two.trans (by norm_num),three.trans (by norm_num)⟩
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg stage state.positive
    (entered.trans (finiteExitCap_le_uniform ag blocks budget guard hg stage))
    state.width_pos state.width_le_one
  have nativeEq := smoothedCorrectionPair_eq_physical ag c s (blocks.block stage).grade
    (show 0<β from width.1) state.position demand
  have close : dist (physicalShapeJetAt field y) (physicalShapeJetAt baseline y) < δ/8 := by
    have estimate := move c s small w.μ hμ unit F state.position installed.1 state.smooth
      elliptic.relative (check.trans within) (blocks.block stage).grade β width.1 width.2.2 demand
      i room openRoom seen baseJets (terminalCarrierFrame w frame) strength paidColumns y marked reg
    have pairEq : pair = smoothedCorrectionPair (blocks.block stage).grade ((s:ℝ)*β)
        ag.part ag.chart ag.cutoff state.position demand := nativeEq
    dsimp only [field,moved,f₁,Fbar]
    rw [pairEq]
    exact estimate
  have reached : dist (field y,fderiv ℝ field y) (old,fast) < δ/2 := by
    refine (dist_triangle (physicalShapeJetAt field y) (physicalShapeJetAt baseline y)
      (old,fast)).trans_lt ?_
    linarith only [close,approx]
  have derivative : fderiv ℝ field y ≠ 0 := by
    rcases nz with reserve | already
    · intro zero
      have speed := (max_lt_iff.mp (show
        max (dist (field y) old) (dist (fderiv ℝ field y) fast) < δ/2 from reached)).2
      rw [zero] at speed
      exact (not_lt_of_ge reserve) (registered_speed_norm fast _ speed)
    · exact already
  exact entrance observer b η w frame blocks.block c s small g F stage order state low α guard source
    balls a member y marked visible dim one image cut middle old fast bound₀ bound₁ rank reached.le
    derivative par x floorX force regular

#print axioms registered_affine_chart_from_installed_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
