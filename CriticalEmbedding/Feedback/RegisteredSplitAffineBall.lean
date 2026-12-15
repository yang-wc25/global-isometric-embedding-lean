import CriticalEmbedding.Feedback.RegisteredConnectionObstruction
import CriticalEmbedding.Feedback.RegisteredAffineReadings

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

/-- A quoted inverse at the exact center suffices: propagate on the
actual ball without inserting a second nominal row or a late inverse price. -/
theorem registered_right_through_motion {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : V →L[ℝ] W) (R : W →L[ℝ] V) {K η : ℝ} (right : Function.RightInverse R A)
    (base : ‖R‖ ≤ K) (motion : ‖B-A‖ ≤ η) (small : η*K ≤ 1/2) :
    ∃ S : W →L[ℝ] V, B.comp S = ContinuousLinearMap.id ℝ W ∧ ‖S‖ ≤ 2*K := by
  let U : W →L[ℝ] W := B.comp R
  have nonneg : 0 ≤ K := (norm_nonneg R).trans base
  have lower (x : W) : ‖x‖ ≤ 2*‖U x‖ := by
    have move : ‖U x-x‖ ≤ 1/2*‖x‖ := by
      calc
        _ = ‖(B-A) (R x)‖ := by
          change ‖B (R x)-x‖ = _
          rw [ContinuousLinearMap.sub_apply,right x]
        _ ≤ ‖B-A‖ * ‖R x‖ := (B-A).le_opNorm _
        _ ≤ η*(K*‖x‖) := mul_le_mul motion
          ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right base (norm_nonneg x)))
          (norm_nonneg _) ((norm_nonneg _).trans motion)
        _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right small (norm_nonneg x)
    have t : ‖x‖ ≤ ‖U x‖ + ‖U x-x‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (U x) (U x-x)
    linarith only [move,t]
  have inj : Function.Injective U.toLinearMap := by
    intro x y hxy
    have zero : U (x-y) = 0 := by rw [map_sub,show U x = U y from hxy,sub_self]
    have z := lower (x-y)
    rw [zero,norm_zero,mul_zero] at z
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))
  let V₀ : W ≃L[ℝ] W := (LinearEquiv.ofBijective U.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := U.toLinearMap) rfl).1 inj⟩).toContinuousLinearEquiv
  have inv (x : W) : U (V₀.symm x) = x := V₀.apply_symm_apply x
  refine ⟨R.comp V₀.symm.toContinuousLinearMap, ?_, ?_⟩
  · exact ContinuousLinearMap.ext (fun x => inv x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
    have hs := lower (V₀.symm x)
    rw [inv x] at hs
    calc
      _ ≤ ‖R‖*‖V₀.symm x‖ := R.le_opNorm _
      _ ≤ K*(2*‖x‖) := mul_le_mul base hs (norm_nonneg _) nonneg
      _ = _ := by ring

/-- Use the split installation at the registered stage. The selected
entry can be inserted into the old amplitude menu. The cap on the slope
is allowed to see the terminal prefix charge, but not the selected map.
The final inverse is on the actual chart, at every point of the same
observation ball; no later compactness choice enters its value. -/
theorem FundedPolarChartCover.registered_split_affine_ball
    [T2Space M] [CompactSpace M] [BoundarylessManifold IM M]
    {q : ℕ} {Z : Type*} {collars : PrefixChartCollars atlas q} {patch : Z → Set M}
    (rooms : FundedPolarChartCover atlas collars patch)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Pnt)
    (stage m J : ℕ) (ord : 1 ≤ J) (L α early room U A B K b η : ℝ)
    (hα : 0 < α) (he : 0 ≤ early) (hl : 0 ≤ room) (hu : 0 ≤ U)
    (ha : 0 ≤ A) (hf : 0 ≤ B) (hk : 0 ≤ K) (hb : 0 < b) (hη : 0 < η) :
    ∃ entry > (0:ℝ), ∀ fixed : ℝ, ∃ slopeCap > (0:ℝ),
    ∀ (block : ℕ → TransferBlock) (order : ℕ),
      (block stage).grade = m → J+514 ≤ order →
    ∀ (c : Idx → Pnt) (s : Rad₁) (small : (s:ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ slopeCap →
    ∀ (g : Reference.Draft.Metric n M) (F : M → Target), ContMDiff IM 𝓘(ℝ,Target) ∞ F →
    ∀ N₀ : ℕ, J+513 ≤ N₀ → ConnectionSplitRows atlas N₀ early fixed F s μ →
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
      WeightedJetBound J ⟨t,ht⟩ V N.row (A+η) ∧
      WeightedJetBound J ⟨t,ht⟩ V (fderiv ℝ N.row) (B+η) ∧
      WeightedJetBound J ⟨t,ht⟩ V N.frame (1+η) := by
  let δ := min η ((1/2)/(K+1))
  have plus : 0 < K+1 := add_pos_of_nonneg_of_pos hk one_pos
  have live : 0 < δ := lt_min hη (div_pos (by norm_num) plus)
  have smallDebt : δ*K ≤ 1/2 := by
    calc
      _ ≤ δ*(K+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) live.le
      _ ≤ _ := (le_div_iff₀ plus).mp (min_le_right η ((1/2)/(K+1)))
  have capδ : δ ≤ η := min_le_left _ _
  obtain ⟨entry,hentry,choosePrice⟩ :=
    rooms.registered_affine_readings (qFrame:=qFrame) tensor stage m J ord L α
      early room U A B K b δ hα he hl hu ha hf hk hb live
  refine ⟨entry,hentry,?_⟩
  intro fixed
  obtain ⟨slope,hsl,go⟩ := choosePrice (max fixed 1) (zero_le_one.trans (le_max_right _ _))
  refine ⟨slope,hsl,?_⟩
  intro block order grade enough c s small μ positive under g F smooth depth paidDepth
    rows state check source low std exponent entered β native σ current demand pair Fbar
    a member i e y marked actual N domain cap frame affine metric center rank first par x floorX t V
  have high (z : Pnt) (hz : z∈atlas.observationSet c s i) (k : ℕ) (hk' : k ≤ J+513) :
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
        (nativePosition (F ∘ ((atlas.chart i).symm : Pnt→M)) (c i) s) z‖ ≤
        early + 1 + (if k=0 then max fixed 1 else 1) := by
    have cover := rows.2.2 c i z hz k (hk'.trans paidDepth)
    by_cases zero : k = 0
    · rw [if_pos zero]
      exact cover.1
    · rw [if_neg zero,add_assoc]
      exact (cover.2.1 (show 1 ≤ k by omega)).trans (by norm_num)
  obtain ⟨ht,unit,chart,move,table,speed,framePaid⟩ :=
    go block order grade enough c s small μ positive under g F smooth state check
      source low std exponent entered a member y marked high actual N cap frame affine
      metric center rank first par x floorX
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

#print axioms registered_right_through_motion
#print axioms FundedPolarChartCover.registered_split_affine_ball

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
