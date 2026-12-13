import CriticalEmbedding.Feedback.FundedFirstMotion
import CriticalEmbedding.Feedback.FundedOperatorJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedQuadraticJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedQuadraticJetsFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedQuadraticJetsFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M


/-- Extending the demand price to derivative order zero only uses
the same deterministic band receipt as the higher orders. -/
theorem FundedBandRows.movement_tensor {ag : BufferedScalarAtlas idx n M}
    {site : Site} {r N₀ : ℕ} {pars : PhysicalFeedbackParameters n r}
    {cost : NativeGridSeedCosts} {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows ag pars cost N₀ L tol site)
    (low : (tol:ℝ) ≤ (cost.determinant 0:ℝ)) (m : ℕ) (a : idx) (z : X)
    (hz : z ∈ site.obs a) (k : ℕ) (hk : k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target) :
    let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ForcingJet (k+1) w (site.chart a).target {z} (chartTensorField (site.chart a) site.demand.val)
      (fundedDemandJetQuote ag r m) := by
  intro w
  have loss : 0 ≤ pars.detLoss :=
    add_nonneg pars.eta_pos.le (mul_nonneg (by positivity) pars.beta_pos.le)
  have hp := (cost.determinant 0).2
  let Δ := (cost.determinant 0:ℝ)⁻¹
  have reserve : site.amplitude^pars.detLoss ≤ (cost.determinant 0:ℝ)*Δ :=
    (Real.rpow_le_one site.positive.le site.small loss).trans_eq (mul_inv_cancel₀ hp.ne').symm
  have limit : (tol:ℝ)*Δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right low (inv_nonneg.mpr hp.le)).trans_eq (mul_inv_cancel₀ hp.ne')
  let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3
  have nn : 0 ≤ fundedDemandJetQuote ag r m :=
    (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ ⊕ ℕ) ag
      (Checks.outputGrade (blockExponent r)) d).choose_spec.1
  refine ⟨smooth,smooth.of_le (by simp),nn,?_⟩
  intro t ht y hy
  rw [mem_singleton_iff.mp hy]
  have read := ((band 0 Δ reserve (blockExponent r) (Or.inl rfl)).2 a z hz).2.2 d t
    (by dsimp only [d]; omega)
  exact read.trans (mul_le_of_le_one_left nn (pow_le_one₀
    (mul_nonneg tol.2.le (inv_nonneg.mpr hp.le)) limit))

variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)

/-- At the first solve the operator is charged at the original coarse
radius. The numerator retains the complete seed loss and the gain
of three half powers of inverse width less one coarse derivative. -/
theorem funded_quadratic_motion_jet
    {r m N₀ : ℕ} {pars : PhysicalFeedbackParameters n r} {cost : NativeGridSeedCosts}
    {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas pars cost.buffered N₀ L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (src : ∀ l, tsupport (part l) ⊆ (site.chart (chart l)).source)
    (mapped : ∀ l, (N l).support = site.chart (chart l) '' tsupport (part l))
    (smooth : ∀ a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target)
    (a : idx) (z : X) (hz : z ∈ site.obs a) (k : ℕ)
    (hk : k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0+2)
    (high :
      let A := fundedReturnOperator site chart part N a
      let f := chartTensorField (site.chart a) site.demand.val
      (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1 / 2 <
        Real.sqrt (site.amplitude^(blockExponent r))^k *
          ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖) :
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
    let T := fundedDemandJetQuote site.atlas r m
    let gain := ((cost.mean 0).loss:ℝ)*(pars.β+pars.η) + 3*site.exponent/2 - blockExponent r/2
    let w := Real.sqrt (site.amplitude^(blockExponent r))
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      ((cost.mean 0).coefficient:ℝ)*site.amplitude^(-gain) /
          (1+2*(2:ℝ)^(d+3)*T) <
        w^i*‖iteratedFDeriv ℝ i (fundedReturnOperator site chart part N a) z‖ := by
  intro d T gain w
  let e := site.chart a
  let A := fundedReturnOperator site chart part N a
  let f := chartTensorField e site.demand.val
  let Q := ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖
  let V₀ := (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have reg : ContDiffOn ℝ ∞ A e.target := fun y hy ↦
    (fundedReturnOperator_smooth site chart part N src mapped a y hy).contDiffWithinAt
  have jet := band.movement_tensor low m a z hz k hk (smooth a)
  obtain ⟨i,ip,ik,price⟩ := funded_moving_operator_jet e.open_target hit reg jet
  let R := w^i * ‖iteratedFDeriv ℝ i A z‖
  have hp := site.positive
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nn : 0 ≤ T := jet.budget.2.1
  have rn : 0 ≤ R := mul_nonneg (pow_nonneg wp.le _) (norm_nonneg _)
  have power : (2:ℝ)^(k+1) ≤ (2:ℝ)^(d+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have exactScale : ((cost.mean 0).coefficient:ℝ)*site.amplitude^(-gain) = w * V₀ := by
    have identity : site.δ = site.amplitude^site.exponent := rfl
    simp only [w,V₀,ForcingSeedRate.value,Nat.cast_one,mul_one,identity,
      Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    rw [show -gain = blockExponent r*(1/2) +
      (-((cost.mean 0).loss:ℝ)*(pars.β+pars.η)+site.exponent*(-3/2)) by dsimp only [gain]; ring]
    simp only [Real.rpow_add hp]
    ring
  refine ⟨i,ip,ik,?_⟩
  have dp : 0 < 1+2*(2:ℝ)^(d+3)*T := by positivity
  rw [div_lt_iff₀ dp,exactScale]
  change V₀/2 < w^k*Q at high
  change w^(k+1)*Q ≤ (2:ℝ)^(k+1)*R*T at price
  calc
    _ = 2*w*(V₀/2) := by ring
    _ < 2*w*(w^k*Q) := mul_lt_mul_of_pos_left high (by positivity)
    _ = 2*(w^(k+1)*Q) := by rw [pow_succ]; ring
    _ ≤ 2*((2:ℝ)^(d+3)*R*T) := mul_le_mul_of_nonneg_left
      (price.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power rn) nn)) (by norm_num)
    _ ≤ R*(1+2*(2:ℝ)^(d+3)*T) := by linarith only [rn]

#print axioms funded_quadratic_motion_jet

#print axioms FundedBandRows.movement_tensor
end FundedQuadraticJets
end CriticalEmbedding.Convergence
end
