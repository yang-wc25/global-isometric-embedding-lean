import CriticalEmbedding.Feedback.RegisteredJoinedAffineBall
import CriticalEmbedding.Feedback.RegisteredAffineEntrance

/-! The source row, derivative, frame and moving right inverse are
bought on the same embedded graph and the actual first failed packet.
The entry cap precedes all initial budgets. Only the late cap may
depend on μ, and it leaves slots zero and one completely unchanged. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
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

/-- The chart is still the measured one; full rank and first jets
are paid only at the centre. -/
def RegisteredAffineBallAt (observer : ℕ → ℕ)
    (U A B K b η : ℝ) (block : ℕ → TransferBlock)
    (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (F : M → Target) (μ : ℝ) (stage : ℕ) (state : State) : Prop :=
    let β := state.width*state.amplitude^(block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s small
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ a ∈ rooms.centers, let i := rooms.chart a
    let e := native.chart i
    ∀ y : Pnt, c i + (s:ℝ) • y ∈ Metric.ball (ag.chart i a) (rooms.radius a/8) →
    ∀ (actual : Pnt → Output →L[ℝ] Target) (N : NormalMeanChart S qFrame Fbar e σ),
      N.domain = e.target ∩ {z | Surjective (N.row z)} →
      ‖actual y‖ ≤ U → ‖N.frame y‖ ≤ 1 → AffineMeasuredShapeChart j Fbar e σ y actual N →
    ∀ metric : S ≃L[ℝ] StrongDual ℝ S, FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖ ≤ A → ‖fderiv ℝ N.row y‖ ≤ B →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∃ ht : 0 < t, t ≤ 1 ∧ V ⊆ ag.observationSet c s i ∩ N.domain ∧
      (∀ z∈V, ∃ R : Output →L[ℝ] S, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.row (A+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (B+η) ∧
      WeightedJetBound (observer stage) ⟨t,ht⟩ V N.frame (1+η)

/-- Eliminate the affine-chart and uniform-right-inverse inputs at the
actual failed state.  Changing the force leaves both the affine frame and
the full ordered table literally equal, including the derivative of the row.
The price K is independent of the later state, pulse, window and chart. -/
theorem registered_affine_chart_at_failure
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∀ (observer : ℕ → ℕ) (b η : ℝ)
      {d : ℕ} {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
      (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) qFrame)
      (block : ℕ → TransferBlock) (c : L → X) (s : Pos) (small : (s:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (F : M → Target) (stage order : ℕ)
      (state : State) (low α charge : ℝ),
      PhysicalCorrectionOrderAt ag c s block g F w.μ low α charge stage order state →
      RegisteredAffineBallAt (qFrame:=qFrame) j ag rooms observer 1 (δ/2+A) (δ/2+A) K b η
        block c s small g F w.μ stage state →
    let β := state.width*state.amplitude^(block stage).ε
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s small
    let σ := (s:ℝ)*w.μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (block stage).grade β native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ a ∈ rooms.centers, let i := rooms.chart a
    let e := native.chart i
    let f₀ := nativePosition (F ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let f₁ := nativePosition (Fbar ∘ ((ag.chart i).symm : Pnt→M)) (c i) s
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow j w.μ f₁ moved strength
    ∀ y : Pnt, c i + (s:ℝ) • y ∈ Metric.ball (ag.chart i a) (rooms.radius a/8) →
      y ∈ e.target → Module.finrank ℝ Target=Module.finrank ℝ Pnt+Module.finrank ℝ Output →
      1 ≤ w.C →
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) →
      (∀ l:Fin qFrame, frame.kind l=.ordinary → 0≤frame.cutoff l y ∧ frame.cutoff l y≤1) →
      fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y →
    ∀ (old : S →L[ℝ] Output) (fast : Pnt →L[ℝ] S →L[ℝ] Output),
      ‖old‖ ≤ A → ‖fast‖ ≤ A →
      (∀ B : S →L[ℝ] Output, ‖B-old‖ ≤ δ → Surjective B) →
      dist (field y,fderiv ℝ field y) (old,fast) ≤ δ/2 →
      fderiv ℝ field y ≠ 0 →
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
  obtain ⟨K,hK,prepaid⟩ := registered_affine_paid_entrance (n:=n) (qFrame:=qFrame)
    metric positive A δ hδ 1
  refine ⟨K,hK,?_⟩
  intro observer b η d Reg La Do Co _ _ _ w frame block c s small g F stage order state
    low α charge source balls β native σ current demand pair Fbar a member i e f₀ f₁
    moved strength actual field y marked hy dim one image cut middle old fast bound₀ bound₁
    rank close nz par x floorX t V force regular
  have sourceFacts := source.native_source small
  let offset := (s:ℝ)⁻¹ • Fbar ((ag.chart i).symm (c i))
  have centered (z : Pnt) : f₁ z = (s:ℝ)⁻¹ • Fbar (e.symm z)-offset :=
    smul_sub (s:ℝ)⁻¹ _ _
  obtain ⟨N,domain,_,stress,met,val,first,affine,unit,norm,center,price,speed,attach⟩ :=
    prepaid j w frame f₀ f₁ y one image cut middle old fast bound₀ bound₁ rank close nz
      Fbar e (s:ℝ) offset s.2 hy dim sourceFacts.1 sourceFacts.2.1 (native.maximal i) centered
  obtain ⟨ht,smallT,inside,inverses,motion,paid⟩ :=
    balls a member y marked actual N domain unit norm affine metric center price speed par x floorX
  have outer : Metric.closedBall y (2*(t/2)) ⊆ N.domain := by
    rw [show 2*(t/2)=t by ring]
    exact fun z hz => (inside hz).2
  obtain ⟨W,sameDomain,sameStress,sameMet,sameRow,sameFrame,fee⟩ :=
    attach (t/2) (half_pos ht) outer force (regular.mono N.inside)
  have sameChart : AffineMeasuredShapeChart j Fbar e σ y actual W := by
    obtain ⟨change,values,frames⟩ := affine
    exact ⟨change,sameRow.trans values,sameFrame.trans frames⟩
  refine ⟨W,ht,smallT,?_,?_,sameStress.trans stress,sameMet.trans met,?_,?_,sameChart,fee,?_,?_,?_⟩
  · rw [sameDomain]; exact inside
  · rw [sameDomain,sameRow]; exact domain
  · rw [sameRow]; exact val
  · rw [sameRow]; exact first
  · rw [sameRow]; exact inverses
  · rw [sameRow,sameFrame]; exact motion
  · rw [sameRow,sameFrame]; exact paid

#print axioms registered_affine_chart_at_failure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
