import CriticalEmbedding.Feedback.FundedInverseSchedule

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Phase1
  Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
open Installation.DonorGramJets (nativeScale)
open Installation.NativeTangentialLeakageJets
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n q : ℕ} {M idx S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The first amplitude only needs the initial allowance. Prices chosen
after this request do not license decreasing the installed amplitude. -/
theorem funded_entry_request_le (ag : BufferedScalarAtlas idx n M)
    (blocks : PhysicalTransferBlocks ag) {guard mc : ℝ} (hg : 0 < guard)
    (mcPos : 0 < mc) {request : ℕ → ℝ} (req : ∀ k, 0 < request k) :
    installedQuarticAmplitude ag blocks (weightInitialAllowance request mc) guard hg ≤ request 0 := by
  have start := installedQuarticAmplitude_spec ag blocks (weightInitialAllowance request mc)
    (weightInitialAllowance_pos req mcPos) guard hg
  exact start.2.2.trans ((finiteExitCap_le_uniform ag blocks _ guard hg 0).trans
    ((min_le_left _ _).trans (min_le_left _ _)))

/-- The tail of a request does not alter the selected first amplitude. -/
theorem funded_entry_request_same (ag : BufferedScalarAtlas idx n M)
    (blocks : PhysicalTransferBlocks ag) {guard mc : ℝ} (hg : 0 < guard)
    {request later : ℕ → ℝ} (same : request 0 = later 0) :
    installedQuarticAmplitude ag blocks (weightInitialAllowance request mc) guard hg =
      installedQuarticAmplitude ag blocks (weightInitialAllowance later mc) guard hg :=
  installedQuarticAmplitude_initial_congr ag blocks _ _ guard hg
    (congrArg (fun x ↦ min x mc) same)

/-- The same threshold pays the finite family, its sum and its product
with any one cost fixed before the slope. Empty families are allowed. -/
theorem funded_room_slope_window {I : Type*} [Fintype I] (P : I → ℝ)
    {ε : ℝ} (hp : 0 < ε) (cost : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ μ ∈ Ioo 0 u,
      μ < ε ∧ μ * |cost| < ε ∧ (∀ i, μ * |P i| < ε) ∧
      μ * (1 + |cost|) * (1 + ∑ i, |P i|) < ε := by
  let T := ∑ i, |P i|
  have nn : 0 ≤ T := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have left : 1 ≤ 1 + |cost| := le_add_of_nonneg_right (abs_nonneg _)
  have right : 1 ≤ 1 + T := le_add_of_nonneg_right nn
  refine ⟨ε / ((1 + |cost|) * (1 + T)),div_pos hp (by positivity),?_⟩
  intro μ live
  have pos := live.1
  have bound : μ * (1 + |cost|) * (1 + T) < ε := by
    rw [mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp live.2
  have step : μ * (1 + |cost|) < ε :=
    (le_mul_of_one_le_right (by positivity) right).trans_lt bound
  have unit := le_mul_of_one_le_right pos.le left
  refine ⟨unit.trans_lt step,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) pos.le).trans_lt step,?_,bound⟩
  intro l
  have single : |P l| ≤ T := Finset.single_le_sum
    (f:=fun i ↦ |P i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ l)
  exact (mul_le_mul unit (single.trans (le_add_of_nonneg_left zero_le_one))
    (abs_nonneg _) (by positivity)).trans_lt bound

/-- Preserve the chart purchase and the original initial amplitude.
The slope may now be prescribed throughout a positive interval chosen
after all room prices and the graph ratio are known. -/
theorem NativeNormalPricedComponentRun.slopeWindow
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {g : Reference.Draft.Metric n M}
    {h7 : 7 ≤ n} {heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {chord gap L₀ α₀ guard : ℝ} {hg : 0 < guard}
    {labels : Type*} [DecidableEq labels] {velocity errorFee : ℕ → Fin 4 → ℝ≥0}
    {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {jg : S ≃ₗ[ℝ] SymmetricSquare X} {q J : ℕ} {B : ℝ} {high : ℕ → ℕ → ℝ}
    (run : Endpoint.NativeNormalPricedComponentRun ag g h7 heightMap chord gap L₀ α₀ guard hg
      labels velocity errorFee sampling jg q J B high) :
  ∃ blocks : PhysicalTransferBlocks ag,
      (ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
        (Convergence.Checks.outputGrade (blockExponent (r+1))) (velocity r) (errorFee r)) (fun r ↦ quarticBlockVelocityPrice (velocity r)) ∧
        ∀ r, CorrectionSourceObservation ag (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
    ∃ (mc : ℝ) (mcPos : 0 < mc), WeightMetricAllowance g ag mc ∧ ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
      let analytic := weightInitialAllowance request mc
      let h := installedQuarticAmplitude ag blocks analytic guard hg
      let spec := installedQuarticAmplitude_spec ag blocks analytic (weightInitialAllowance_pos req mcPos) guard hg
      let depth := nativeGridFeedbackDepth n
      h ≤ request 0 ∧
      ∃ (rooms : Finset M) (chart : ↥rooms → idx) (fullPrice : ↥rooms → ℝ)
        (maxA ratio : ℝ), 0 < maxA ∧ 0 < ratio ∧
      ∀ ε : ℝ, 0 < ε → ∀ cost : ℝ, ∃ upper : ℝ, 0 < upper ∧
        ∀ μ : ℝ, ∀ live : μ ∈ Ioo 0 upper,
        μ < ε ∧ μ * |cost| < ε ∧ (∀ l, μ * |fullPrice l| < ε) ∧
        μ * (1 + |cost|) * (1 + ∑ l, |fullPrice l|) < ε ∧
        ∃ A ∈ Ioo 0 maxA, μ = A * ratio ∧
      ∃ (F : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
        (e : {v : ℝ // 0 < v}) (hμ₁ : μ ≤ 1)
        (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) F (chord/2) (gap/4)),
        2 ≤ I.K ∧
        Endpoint.FundedNormalInverseRows ag jg q F e μ guard B J high rooms chart fullPrice ∧
        (∀ c : idx → X, ∃ narrow : (e:ℝ) ≤ 1,
          (∀ (P : PhysicalFeedbackParameters n 0) (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
            (cost : NativeGridSeedCosts), 1 ≤ (cost.meanError 0:ℝ) →
            FundedQuietDemand (reachedMixedPhysicalSite ag blocks c e narrow g F smooth μ live.1 hμ₁ 0 P
              (PhysicalIterationState.first h spec.1 spec.2.1) windows) 0
                (Convergence.Checks.outputGrade (blockExponent (0+1))) cost) ∧
          ∃ (budget : ℕ → ℝ) (rowPrice : ℝ),
          (∀ r, 0 < budget r ∧ budget r ≤ analytic r) ∧ budget 0 = analytic 0 ∧
          installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
          EndpointReferenceTable ag blocks c e F budget guard hg ∧
          InstalledReferenceRows ag blocks.block c e F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
          EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c e narrow g F μ L₀ α₀ h budget guard hg ∧
          FeedbackReferenceTables ag c e F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
          ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → tail 0 = budget 0 →
          EndpointReferenceTable ag blocks c e F tail guard hg ∧
          EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c e narrow g F μ L₀ α₀ h tail guard hg ∧
          (ReachedFeedbackComponents (κ:=labels) ag blocks depth g F smooth μ live.1 hμ₁ c e narrow velocity errorFee tail
            sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice →
            UniformFeedbackPhysicalSeries ag blocks (allQuarticOrders blocks depth) g F μ c e narrow velocity errorFee tail
              (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)) := by
  obtain ⟨blocks,ticket,mc,mcPos,metric,install⟩ := run
  refine ⟨blocks,ticket,mc,mcPos,metric,?_⟩
  intro request req analytic h spec depth
  obtain ⟨rooms,chart,fullPrice,maxA,ratio,posA,atA⟩ := install request req
  have posRatio : 0 < ratio := by
    obtain ⟨_,_,_,_,positive,_,_,_,slope,_⟩ :=
      atA (maxA/2) ⟨half_pos posA,half_lt_self posA⟩
    exact pos_of_mul_pos_right (positive.trans_eq slope) (half_pos posA).le
  refine ⟨funded_entry_request_le ag blocks hg mcPos req,rooms,chart,fullPrice,maxA,ratio,
    posA,posRatio,?_⟩
  intro ε hp cost
  obtain ⟨u,hu,paid⟩ := funded_room_slope_window fullPrice hp cost
  refine ⟨min u (maxA*ratio),lt_min hu (mul_pos posA posRatio),?_⟩
  intro μ live
  obtain ⟨small,fee,each,total⟩ := paid μ ⟨live.1,live.2.trans_le (min_le_left _ _)⟩
  let A := μ / ratio
  have hA : A ∈ Ioo 0 maxA :=
    ⟨div_pos live.1 posRatio,(div_lt_iff₀ posRatio).mpr (live.2.trans_le (min_le_right _ _))⟩
  have slope : μ = A * ratio := (div_mul_cancel₀ μ posRatio.ne').symm
  refine ⟨small,fee,each,total,A,hA,slope,?_⟩
  obtain ⟨F,smooth,e,s,_,unit,I,length,actual,rows,series⟩ := atA A hA
  have same : s = μ := actual.trans slope.symm
  clear actual
  subst s
  exact ⟨F,smooth,e,unit,I,length,rows,series⟩

#print axioms funded_entry_request_le
#print axioms funded_entry_request_same
#print axioms funded_room_slope_window
#print axioms NativeNormalPricedComponentRun.slopeWindow

/-- One cap for every room and every degree through the reserved order. -/
theorem funded_room_power_price {I : Type*} [Fintype I] {P : I → ℝ} {J : ℕ} {μ : ℝ}
    (hp : 0 < μ) (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1)
    (l : I) (d : ℕ) (hd : d ≤ J+1) : μ * |P l|^d < 1 := by
  have nonneg : 0 ≤ ∑ i, |P i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have single : |P l| ≤ ∑ i, |P i| :=
    Finset.single_le_sum (f:=fun i ↦ |P i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
  have cmp : |P l| ≤ 1 + ∑ i, |P i| := single.trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg _) cmp d).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right nonneg) hd)) hp.le).trans_lt cheap

/-- The unnormalized price is at most the square root of the slope. -/
theorem funded_room_sqrt_price {I : Type*} [Fintype I] {P : I → ℝ} {J : ℕ} {μ : ℝ}
    (hp : 0 < μ) (one : 1 ≤ J) (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1)
    (l : I) : μ * P l ≤ Real.sqrt μ := by
  have sq := funded_room_power_price hp cheap l 2 (by omega)
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,pow_two μ,mul_assoc]
  exact mul_le_of_le_one_right hp.le sq.le

#print axioms funded_room_power_price
#print axioms funded_room_sqrt_price

end CriticalEmbedding.Endpoint
end
