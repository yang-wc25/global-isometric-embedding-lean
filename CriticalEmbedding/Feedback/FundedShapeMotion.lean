import CriticalEmbedding.Feedback.FundedNormalEscape
import CriticalEmbedding.Feedback.FundedShapeSlots

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedShapeMotion
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedShapeMotionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedShapeMotionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

section Motion
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Slots" => (Fin n × Fin n)

/-- A single scalar response on a frozen shape, with no derivatives of
the shape itself. Its argument is the actual derivative of A. -/
def fundedShapeJet (slot : StrongDual ℝ Y) (A : X → V →L[ℝ] Y) (z : X) (i : ℕ) : ℝ :=
  ‖((ContinuousLinearMap.compL ℝ V Y ℝ) slot).compContinuousMultilinearMap
    (iteratedFDeriv ℝ i A z)‖

theorem fundedShapeJet_nonneg (slot : StrongDual ℝ Y) (A : X → V →L[ℝ] Y) (z : X) (i : ℕ) :
    0 ≤ fundedShapeJet slot A z i := norm_nonneg _

/-- First freeze the witnessing slot on the actual overrun, then
extract a positive derivative order from the scalar return operator.
The factor two accounts for the halved price of the normal projection. -/
theorem FundedShapeBound.motion
    {P : Y →L[ℝ] Y} {slot : Slots → StrongDual ℝ Y} {C : ℝ}
    (test : FundedShapeBound P slot C)
    {U : Set X} {z : X} (op : IsOpen U) (hit : z ∈ U)
    {A : X → V →L[ℝ] Y} (smooth : ContDiffOn ℝ ∞ A U)
    {f : X → V} {w : {t : ℝ // 0 < t}} {D : ℝ} {k : ℕ}
    (field : ForcingJet (k+1) w U {z} f D)
    {a fee : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ fee)
    (bad : fee/4 < a * ‖P.compContinuousMultilinearMap
      (iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z)‖) :
    ∃ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      let Q := 2 * C * ‖(slot b).compContinuousMultilinearMap
        (iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z)‖
      fee/2 < a * Q ∧
      (w:ℝ)^(k+1)*Q ≤ (2:ℝ)^(k+1)*((w:ℝ)^i * (2*C*fundedShapeJet (slot b) A z i))*D := by
  let R := fun y ↦ (A y - A z) (f y)
  obtain ⟨b,hb⟩ := test.multilinear (iteratedFDeriv ℝ (k+1) R z) ha
    (div_nonneg hn (by norm_num : (0:ℝ) ≤ 4)) bad
  let L := (ContinuousLinearMap.compL ℝ V Y ℝ) (slot b)
  let B := L ∘ A
  have sb : ContDiffOn ℝ ∞ B U := L.contDiff.comp_contDiffOn smooth
  obtain ⟨i,ip,ik,price⟩ := funded_moving_operator_jet op hit sb field
  have da : ContDiffAt ℝ ∞ A z := smooth.contDiffAt (op.mem_nhds hit)
  have df : ContDiffAt ℝ ∞ f z := field.smooth.contDiffAt (op.mem_nhds hit)
  have dr : ContDiffAt ℝ (k+1:ℕ) R z :=
    ((da.sub (contDiffAt_const (c:=A z))).clm_apply df).of_le (by simp)
  have eq : (fun y ↦ (B y - B z) (f y)) = slot b ∘ R := by
    funext y
    rw [ContinuousLinearMap.sub_apply]
    change slot b (A y (f y)) - slot b (A z (f y)) = slot b ((A y - A z) (f y))
    rw [ContinuousLinearMap.sub_apply,map_sub]
  rw [eq,(slot b).iteratedFDeriv_comp_left dr le_rfl] at price
  have di : ContDiffAt ℝ i A z := da.of_le (by simp)
  dsimp only [B] at price
  rw [L.iteratedFDeriv_comp_left di le_rfl] at price
  let W := ‖(slot b).compContinuousMultilinearMap (iteratedFDeriv ℝ (k+1) R z)‖
  let H := fundedShapeJet (slot b) A z i
  change fee/4 < a*C*W at hb
  change (w:ℝ)^(k+1)*W ≤ (2:ℝ)^(k+1)*((w:ℝ)^i*H)*D at price
  refine ⟨b,i,ip,ik,?_,?_⟩
  · change fee/2 < a*(2*C*W)
    calc
      _ = 2 * (fee/4) := by ring
      _ < 2 * (a*C*W) := mul_lt_mul_of_pos_left hb (by norm_num)
      _ = _ := by ring
  · calc
      _ = 2*C*((w:ℝ)^(k+1)*W) := by change (w:ℝ)^(k+1)*(2*C*W) = _; ring
      _ ≤ 2*C*((2:ℝ)^(k+1)*((w:ℝ)^i*H)*D) :=
        mul_le_mul_of_nonneg_left price (mul_nonneg (by norm_num) test.nonneg)
      _ = (2:ℝ)^(k+1)*((w:ℝ)^i*(2*C*H))*D := by ring

#print axioms FundedShapeBound.motion
end Motion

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
local notation "Slots" => (Fin n × Fin n)

section Quadratic
variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)

/-- An actual quadratic normal overrun forces one positive derivative
of the aggregate operator against one frozen shape slot, on the same
observation. The threshold is unchanged. -/
theorem funded_quadratic_shape_jet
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
    {P : Y →L[ℝ] Y} {slot : Slots → StrongDual ℝ Y} {C : ℝ}
    (test : FundedShapeBound P slot C)
    (normal :
      let A := fundedReturnOperator site chart part N a
      let f := chartTensorField (site.chart a) site.demand.val
      (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1 / 4 <
        Real.sqrt (site.amplitude^(blockExponent r))^k * ‖P.compContinuousMultilinearMap
          (iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z)‖) :
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
    let T := fundedDemandJetQuote site.atlas r m
    let gain := ((cost.mean 0).loss:ℝ)*(pars.β+pars.η) + 3*site.exponent/2 - blockExponent r/2
    let w := Real.sqrt (site.amplitude^(blockExponent r))
    ∃ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      ((cost.mean 0).coefficient:ℝ)*site.amplitude^(-gain) / (1+2*(2:ℝ)^(d+3)*T) <
        w^i * (2*C*fundedShapeJet (slot b) (fundedReturnOperator site chart part N a) z i) := by
  intro d T gain w
  let e := site.chart a
  let A := fundedReturnOperator site chart part N a
  let f := chartTensorField e site.demand.val
  let V₀ := (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have reg : ContDiffOn ℝ ∞ A e.target := fun y hy ↦
    (fundedReturnOperator_smooth site chart part N src mapped a y hy).contDiffWithinAt
  have jet := band.movement_tensor low m a z hz k hk (smooth a)
  have hp := site.positive
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dp : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have vn : 0 ≤ V₀ := (cost.mean 0).value_nonneg hp.le dp.le _ _
  obtain ⟨b,i,ip,ik,high,price⟩ :=
    test.motion e.open_target hit reg jet (pow_nonneg wp.le k) vn normal
  let Q := 2*C*‖(slot b).compContinuousMultilinearMap
    (iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z)‖
  let R := w^i * (2*C*fundedShapeJet (slot b) A z i)
  have nn : 0 ≤ T := jet.budget.2.1
  have rn : 0 ≤ R := mul_nonneg (pow_nonneg wp.le _)
    (mul_nonneg (mul_nonneg (by norm_num) test.nonneg) (fundedShapeJet_nonneg (slot b) A z i))
  have power : (2:ℝ)^(k+1) ≤ (2:ℝ)^(d+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have exactScale : ((cost.mean 0).coefficient:ℝ)*site.amplitude^(-gain) = w * V₀ := by
    have identity : site.δ = site.amplitude^site.exponent := rfl
    simp only [w,V₀,ForcingSeedRate.value,Nat.cast_one,mul_one,identity,
      Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    rw [show -gain = blockExponent r*(1/2) +
      (-((cost.mean 0).loss:ℝ)*(pars.β+pars.η)+site.exponent*(-3/2)) by dsimp only [gain]; ring]
    simp only [Real.rpow_add hp]
    ring
  refine ⟨b,i,ip,ik,?_⟩
  have denominator : 0 < 1+2*(2:ℝ)^(d+3)*T := by positivity
  rw [div_lt_iff₀ denominator,exactScale]
  change V₀/2 < w^k*Q at high
  change w^(k+1)*Q ≤ (2:ℝ)^(k+1)*R*T at price
  calc
    _ = 2*w*(V₀/2) := by ring
    _ < 2*w*(w^k*Q) := mul_lt_mul_of_pos_left high (by positivity)
    _ = 2*(w^(k+1)*Q) := by rw [pow_succ]; ring
    _ ≤ 2*((2:ℝ)^(d+3)*R*T) := mul_le_mul_of_nonneg_left
      (price.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power rn) nn)) (by norm_num)
    _ ≤ R*(1+2*(2:ℝ)^(d+3)*T) := by linarith only [rn]


#print axioms funded_quadratic_shape_jet
end Quadratic

section Fourth
variable {J F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "params" => pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost


/-- The fourth-order overrun forces a single normalized shape slot of
the very same return operator, with the original exponent and floor. -/
theorem funded_fourth_shape_jet
    (src : ∀ l, tsupport (part l) ⊆ (site.chart (chart l)).source)
    (mapped : ∀ l, (N l).support = site.chart (chart l) '' tsupport (part l))
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (P : QuarticMeanField n M)
    (quiet : ¬ FundedTotalVelocity site P r m ((params).β+(params).η) cost)
    (a : idx) (z : X) (hz : z ∈ site.obs a) (k : ℕ)
    {Π₀ : Y →L[ℝ] Y} {slot : Slots → StrongDual ℝ Y} {C : ℝ}
    (test : FundedShapeBound Π₀ slot C) :
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    k ≤ d+2 →
    L₂/4 < ((d+3:ℕ):ℝ) * (site.δ^k * ‖Π₀.compContinuousMultilinearMap
      (iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z)‖) →
    ∃ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      fundedOperatorJetFloor d ((cost.mean 0).coefficient:ℝ) site.amplitude
        site.exponent (blockExponent r) k i < site.δ^i * (2*C*fundedShapeJet (slot b) A z i) := by
  intro d L₂ A f hk normal
  let e := site.chart a
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have smooth : ContDiffOn ℝ ∞ A e.target := fun y hy ↦
    (fundedReturnOperator_smooth site chart part N src mapped a y hy).contDiffWithinAt
  have step : k+1 ≤ d+3 := by omega
  have raw := funded_negative_gram_jet site P r m cost ((params).β+(params).η)
    a z hz (k+1) step quiet
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have nn : 0 ≤ L₂ := mul_nonneg
    (mul_nonneg (zero_le_one.trans unit) (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg dp.le _)
  have an : 0 ≤ ((d+3:ℕ):ℝ) * site.δ^k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg dp.le _)
  obtain ⟨b,i,ip,ik,high,price⟩ := test.motion e.open_target hit smooth raw an nn
    (normal.trans_eq (mul_assoc _ _ _).symm)
  have scale := funded_moving_operator_scale (h:=site.amplitude) (x:=site.exponent)
    (b:=blockExponent r) (τ:=(params).β+(params).η) (M:=(cost.meanMovement 2:ℝ))
    (a:=((d+3:ℕ):ℝ)) site.positive (Nat.cast_nonneg _) (cost.mean 0) k i
    (high.trans_eq (mul_assoc _ _ _)) price
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  refine ⟨b,i,ip,ik,?_⟩
  have cn : 0 ≤ 2*C*fundedShapeJet (slot b) A z i :=
    mul_nonneg (mul_nonneg (by norm_num) test.nonneg) (fundedShapeJet_nonneg (slot b) A z i)
  exact funded_operator_jet_floor (x:=site.exponent) (b:=blockExponent r) site.positive
    site.small unit (cost.mean 0) loss d k i hk cn scale

#print axioms funded_fourth_shape_jet
end Fourth
end FundedShapeMotion
end CriticalEmbedding.Convergence
end
