import CriticalEmbedding.Feedback.RegisteredSplitAffineBall

noncomputable section
open Set Function Filter Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
open MeasureTheory GlobalEmbedding.Offline
open scoped MeasureTheory

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Installation.TerminalShapeBudget CriticalEmbedding.ThirdBatch06

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 5200000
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
/-- The actual two-head timing: choose a single early entry, let the
later prefix price set the maximal slope, and only then elect the per-slot
late prices.  The verdict at a positive failed state supplies the *same*
row, derivative, frame and right inverse, whichever side of the split
the state lies on. -/
theorem FundedPolarChartCover.registered_joined_affine_ball
    [T2Space M] [CompactSpace M] [BoundarylessManifold IM M]
    {q : ℕ} {Z : Type*} {collars : PrefixChartCollars atlas q} {patch : Z → Set M}
    (rooms : FundedPolarChartCover atlas collars patch)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Pnt)
    (m : ℕ) (J : ℕ → ℕ) (ord : ∀ r, 1 ≤ J r) (L α early room U A B K b η : ℝ)
    (hα : 0 < α) (he : 0 ≤ early) (hl : 0 ≤ room) (hu : 0 ≤ U)
    (ha : 0 ≤ A) (hf : 0 ≤ B) (hk : 0 ≤ K) (hb : 0 < b) (hη : 0 < η) :
    ∃ entry > (0:ℝ), ∀ fixed : ℝ, ∃ slopeCap > (0:ℝ),
    ∀ μ : ℝ, 0 < μ → μ ≤ slopeCap → ∃ late : ℕ → Rad₁,
    ∀ (block : ℕ → TransferBlock), (block 1).grade = m →
    ∀ (c : Idx → Pnt) (s : Rad₁) (small : (s:ℝ) ≤ 1),
    ∀ (g : Reference.Draft.Metric n M) (F : M → Target), ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ N₀ : ℕ, J 1+513 ≤ N₀ → ConnectionSplitRows atlas N₀ early fixed F s μ →
    ∀ stage : ℕ, 0 < stage → ∀ order : ℕ, J stage+514 ≤ order →
    ∀ (state : State) (check : ℝ),
    PhysicalCorrectionOrderAt atlas c s block g F μ L α check stage order state →
    ‖state.low atlas c s‖ ≤ room →
    PhysicalIterationStandard atlas c s small block g F ((s:ℝ)*μ) stage state →
    (block stage).ε = blockExponent stage/2048 →
    (stage=1 → state.amplitude ≤ entry) →
    (1<stage → state.amplitude ≤ (late stage:ℝ)) →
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
      N.domain = e.target ∩ {z | Surjective (N.row z)} →
      ‖actual y‖ ≤ U → ‖N.frame y‖ ≤ 1 → AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖ ≤ A → ‖fderiv ℝ N.row y‖ ≤ B →
    ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
      blockExponent stage-blockExponent stage/256 ≤ x →
    let t := b*Real.sqrt (state.amplitude^x)
    let V := Metric.closedBall y t
    ∃ ht : 0 < t, t ≤ 1 ∧ V ⊆ atlas.observationSet c s i ∩ N.domain ∧
      (∀ z∈V, ∃ R : Output →L[ℝ] Fibre, (N.row z).comp R = ContinuousLinearMap.id ℝ Output ∧ ‖R‖ ≤ 2*K) ∧
      (∀ z ∈ V, ‖N.row z - N.row y‖ ≤ η ∧ ‖fderiv ℝ N.row z - fderiv ℝ N.row y‖ ≤ η ∧
        ‖N.frame z - N.frame y‖ ≤ η) ∧
      WeightedJetBound (J stage) ⟨t,ht⟩ V N.row (A+η) ∧
      WeightedJetBound (J stage) ⟨t,ht⟩ V (fderiv ℝ N.row) (B+η) ∧
      WeightedJetBound (J stage) ⟨t,ht⟩ V N.frame (1+η) := by
  let δ := min η ((1/2)/(K+1))
  have plus : 0 < K+1 := add_pos_of_nonneg_of_pos hk one_pos
  have live : 0 < δ := lt_min hη (div_pos (by norm_num) plus)
  have smallDebt : δ*K ≤ 1/2 := by
    calc
      _ ≤ δ*(K+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) live.le
      _ ≤ _ := (le_div_iff₀ plus).mp (min_le_right η ((1/2)/(K+1)))
  have capδ : δ ≤ η := min_le_left _ _
  obtain ⟨entry,hentry,priced⟩ := rooms.registered_split_affine_ball (qFrame:=qFrame)
    tensor 1 m (J 1) (ord 1) L α early room U A B K b η hα he hl hu ha hf hk hb hη
  refine ⟨entry,hentry,?_⟩
  intro fixed
  obtain ⟨slope,hsl,firstAt⟩ := priced fixed
  refine ⟨slope,hsl,?_⟩
  intro μ hμ short
  choose tail liveTail lateAt using fun r =>
    rooms.registered_late_affine_readings (qFrame:=qFrame) tensor r (J r) (ord r)
      L α μ U A B K b δ hα hu hf hk hb live
  refine ⟨fun r => ⟨tail r,liveTail r⟩,?_⟩
  intro block grade c s small g F smooth depth paidDepth rows stage positive order enough
    state check source low std exponent headPaid tailPaid
  by_cases firstSlot : stage = 1
  · subst stage
    exact firstAt block order grade enough c s small μ hμ short g F smooth depth paidDepth
      rows state check source low std exponent (headPaid rfl)
  intro β native σ current demand pair Fbar
    a member i e y marked actual N domain cap frame affine metric center rank first par x floorX t V
  obtain ⟨ht,unit,chart,move,table,speed,framePaid⟩ :=
    lateAt stage block order enough c s small g F state check source std exponent
      (tailPaid (by omega)) a member y marked actual N cap frame affine metric center rank first par x floorX
  have inverses (z : Pnt) (hz : z∈V) :=
    registered_right_through_motion (N.row y) (N.row z)
      (metricRowRightInverse metric (N.row y)) center.2.1 center.2.2.1 (move z hz).1 smallDebt
  refine ⟨ht,unit,?_,inverses,?_,?_,?_,?_⟩
  · rw [domain]
    intro z hz
    refine ⟨(chart hz).1,(chart hz).2,?_⟩
    obtain ⟨R,right,_⟩ := inverses z hz
    intro w
    exact ⟨R w,DFunLike.congr_fun right w⟩
  · intro z hz
    have p := move z hz
    exact ⟨p.1.trans capδ,p.2.1.trans capδ,p.2.2.trans capδ⟩
  · have le : A+δ ≤ A+η := add_le_add le_rfl capδ
    exact ⟨table.1.trans le,fun k hk' z hz => (table.2 k hk' z hz).trans le⟩
  · have le : B+δ ≤ B+η := add_le_add le_rfl capδ
    exact ⟨speed.1.trans le,fun k hk' z hz => (speed.2 k hk' z hz).trans le⟩
  · have le : 1+δ ≤ 1+η := add_le_add le_rfl capδ
    exact ⟨framePaid.1.trans le,fun k hk' z hz => (framePaid.2 k hk' z hz).trans le⟩

#print axioms FundedPolarChartCover.registered_joined_affine_ball
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
