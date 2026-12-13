import Mathlib.Data.Nat.Find
import CriticalEmbedding.Feedback.FundedFourthMotion

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFirstMotion
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFirstMotionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFirstMotionFormSpace (n : ℕ) :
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

/-- The complete jet quote is selected with the atlas and grade. -/
def fundedDemandJetQuote (ag : BufferedScalarAtlas idx n M) (r m : ℕ) : ℝ :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ ⊕ ℕ) ag
    (Checks.outputGrade (blockExponent r))
    (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3)).choose

def fundedQuadraticPrice (ag : BufferedScalarAtlas idx n M)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (r m : ℕ) (B : ℝ) : ℝ :=
  2*((1/2 : ℝ)*B*‖integerFeedbackStressRead reader‖*(fundedReturnOverlap ag)^2 *
    fundedDemandJetQuote ag r m)

/-- At the chosen tolerance the determinant factor cancels at every order,
including the extra derivative needed by the movement test. -/
theorem FundedBandRows.movement
    {ag : BufferedScalarAtlas idx n M} {site : Site} {r N : ℕ}
    {pars : PhysicalFeedbackParameters n r} {cost : NativeGridSeedCosts}
    {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows ag pars cost N L tol site)
    (low : (tol:ℝ) ≤ (cost.determinant 0:ℝ)) (m : ℕ) (i : idx) (z : X)
    (hit : z ∈ site.obs i) (k : ℕ) (hk : k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2) :
    Real.sqrt (site.amplitude^(blockExponent r))^(k+1) *
        ‖iteratedFDeriv ℝ (k+1) (chartTensorField (site.chart i) site.demand.val) z‖ ≤
      fundedDemandJetQuote ag r m := by
  have loss : 0 ≤ pars.detLoss :=
    add_nonneg pars.eta_pos.le (mul_nonneg (by positivity) pars.beta_pos.le)
  have hp := (cost.determinant 0).2
  let Δ := (cost.determinant 0:ℝ)⁻¹
  have reserve : site.amplitude^pars.detLoss ≤ (cost.determinant 0:ℝ)*Δ :=
    (Real.rpow_le_one site.positive.le site.small loss).trans_eq (mul_inv_cancel₀ hp.ne').symm
  have limit : (tol:ℝ)*Δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right low (inv_nonneg.mpr hp.le)).trans_eq (mul_inv_cancel₀ hp.ne')
  let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3
  have read := ((band 0 Δ reserve (blockExponent r) (Or.inl rfl)).2 i z hit).2.2 d (k+1)
    (by dsimp only [d]; omega)
  have nn : 0 ≤ fundedDemandJetQuote ag r m :=
    (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ ⊕ ℕ) ag
      (Checks.outputGrade (blockExponent r)) d).choose_spec.1
  exact read.trans (mul_le_of_le_one_left nn (pow_le_one₀
    (mul_nonneg tol.2.le (inv_nonneg.mpr hp.le)) limit))

private theorem funded_coarse_price {h δ w τ : ℝ} (A : ForcingSeedRate)
    (hp : 0 < h) (small : h ≤ 1) (dp : 0 < δ) (d1 : δ ≤ 1)
    (wide : δ ≤ w) (gain : 0 ≤ τ) :
    (A.coefficient:ℝ) ≤ w * A.value h δ τ 1 := by
  have h1 : 1 ≤ h^(-(A.loss:ℝ)*τ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp small (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr A.loss.2) gain)
  have dneg : δ⁻¹ ≤ δ^(-3/2:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge dp d1 (by norm_num)
  simp only [ForcingSeedRate.value,Nat.cast_one,mul_one]
  calc
    _ = δ * ((A.coefficient:ℝ)*1*δ⁻¹) := by
      rw [mul_one,mul_left_comm,mul_inv_cancel₀ dp.ne',mul_one]
    _ ≤ _ := mul_le_mul wide (mul_le_mul (mul_le_mul_of_nonneg_left h1 A.coefficient.2)
      dneg (inv_nonneg.mpr dp.le) (by positivity)) (by positivity) (dp.le.trans wide)

/-- A preselected price absorbs the full fixed map, even though its value
is determined by the eventual partition, frame and right inverse. -/
theorem funded_demand_fixed_velocity
    {ag : BufferedScalarAtlas idx n M} {site : Site} {r N : ℕ}
    {pars : PhysicalFeedbackParameters n r} {cost : NativeGridSeedCosts}
    {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows ag pars cost.buffered N L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (width : site.exponent = blockExponent r + 2*pars.β)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (m : ℕ) (B : ℝ)
    (paid : fundedQuadraticPrice ag reader r m B ≤ ((cost.mean 0).coefficient:ℝ))
    (a : idx) (z : X) (hit : z ∈ site.obs a) (k : ℕ)
    (hk : k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2)
    (f : X → ChartForm X) (eq : f = chartTensorField (site.chart a) site.demand.val)
    (smooth : ContDiffAt ℝ ∞ f z) (A : ChartForm X →L[ℝ] Y)
    (price : ‖A‖ ≤ (1/2:ℝ)*B*‖integerFeedbackStressRead reader‖*(fundedReturnOverlap ag)^2) :
    Real.sqrt (site.amplitude^(blockExponent r))^k * ‖iteratedFDeriv ℝ (k+1) (A ∘ f) z‖ ≤
      (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1 / 2 := by
  let w := Real.sqrt (site.amplitude^(blockExponent r))
  have hp := site.positive
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dp : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have d1 : site.δ ≤ 1 := Real.rpow_le_one hp.le site.small site.exponent_nonneg
  have wide : site.δ ≤ w := by
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp site.small
    linarith only [width,pars.beta_pos,site.exponent_nonneg]
  have row := band.movement low m a z hit k hk
  rw [← eq] at row
  have nn := (mul_nonneg (pow_nonneg wp.le (k+1)) (norm_nonneg _)).trans row
  have linear := A.norm_iteratedFDeriv_comp_left (n:=k+1) smooth (by simp)
  have inner : w^(k+1)*‖iteratedFDeriv ℝ (k+1) (A ∘ f) z‖ ≤ ‖A‖ * fundedDemandJetQuote ag r m := by
    refine (mul_le_mul_of_nonneg_left linear (pow_nonneg wp.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left row (norm_nonneg _)
  have bound := funded_coarse_price (cost.mean 0) hp site.small dp d1 wide
    (add_nonneg pars.beta_pos.le pars.eta_pos.le)
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*w from by positivity)
  calc
    _ = 2*(w^(k+1)*‖iteratedFDeriv ℝ (k+1) (A ∘ f) z‖) := by dsimp only [w]; ring
    _ ≤ fundedQuadraticPrice ag reader r m B :=
      mul_le_mul_of_nonneg_left (inner.trans (mul_le_mul_of_nonneg_right price nn)) (by norm_num)
    _ ≤ _ := (paid.trans bound).trans_eq (by ring)

#print axioms FundedBandRows.movement
#print axioms funded_demand_fixed_velocity

/-- The first quote depends on the atlas, stage and reader alone. The
other two caps are set from the purchased plan, before sampling a state. -/
def FundedMotionReceipt (ag : BufferedScalarAtlas idx n M)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ) (r m : ℕ) (cost : NativeGridSeedCosts)
    (t target : ℝ) : Prop :=
  fundedQuadraticPrice ag reader r m B ≤ ((cost.mean 0).coefficient:ℝ) ∧
  target ≤ (cost.buffered.determinant 0:ℝ) ∧
  t ≤ (fundedFourthMotionLimit ag reader r m cost B:ℝ)

theorem FundedAllMeansPaid.motion
    {r m k : ℕ} {B : ℝ} {cost : NativeGridSeedCosts}
    (paid : FundedAllMeansPaid (n:=n) r m k cost)
    {ag : BufferedScalarAtlas idx n M} {reader : S ≃ₗ[ℝ] SymmetricSquare X}
    (reserve : fundedQuadraticPrice ag reader r m B ≤ (k:ℝ))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ t : ℝ, t ≤ η → FundedMotionReceipt ag reader B r m cost t t := by
  let cap := fundedFourthMotionLimit ag reader r m cost B
  let det := cost.buffered.determinant 0
  refine ⟨min ε (min (det:ℝ) (cap:ℝ)),lt_min pos (lt_min det.2 cap.2),min_le_left _ _,?_⟩
  intro t small
  have one : (k:ℝ) ≤ ((cost.mean 0).coefficient:ℝ) := by
    simpa only [NNReal.coe_natCast] using
      (show ((k:ℝ≥0):ℝ) ≤ ((cost.mean 0).coefficient:ℝ) from paid.2.2.2 0)
  have h := small.trans (min_le_right _ _)
  exact ⟨reserve.trans one,h.trans (min_le_left _ _),h.trans (min_le_right _ _)⟩

#print axioms FundedAllMeansPaid.motion

variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))

/-- The positive-order variation of the response, measured on the actual
input. The frozen response has already been paid for. -/
def FundedQuadraticMotion (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  let w := Real.sqrt (site.amplitude^(blockExponent r))
  let V := (cost.mean 0).value site.amplitude site.δ τ 1
  ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2,
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) site.demand.val
    V/2 < w^k * ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖ ∧
    (k = 0 → V/2 < ‖(fderiv ℝ A z).flip (f z)‖)

theorem funded_quadratic_motion_of_total
    {r N₀ : ℕ} {pars : PhysicalFeedbackParameters n r} {cost : NativeGridSeedCosts}
    {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas pars cost.buffered N₀ L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (width : site.exponent = blockExponent r + 2*pars.β)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (m : ℕ) (B : ℝ)
    (paid : fundedQuadraticPrice site.atlas reader r m B ≤ ((cost.mean 0).coefficient:ℝ))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = reader)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (smooth : ∀ a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target)
    (means : Room → QuarticMeanField n M)
    (formula : FundedOwnerFormula site part owner N site.demand means)
    (bad :
      let name := (Fintype.equivFin Room).symm
      let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
      FundedTotalVelocity site P r m (pars.β+pars.η) cost) :
    FundedQuadraticMotion site chart part N r m (pars.β+pars.η) cost := by
  let name := (Fintype.equivFin Room).symm
  let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
  let w := Real.sqrt (site.amplitude^(blockExponent r))
  let V := (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1
  change FundedTotalVelocity site P r m (pars.β+pars.η) cost at bad
  obtain ⟨a,z,hz,k,hk,big⟩ := bad
  let A := fundedReturnOperator site chart part N a
  let e := site.chart a
  let f := chartTensorField e site.demand.val
  let g := P.field ∘ (e.symm : X → M)
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have tensor : ContDiffAt ℝ ∞ f z := (smooth a).contDiffAt (e.open_target.mem_nhds hit)
  have price := fundedReturnOperator_bound site chart part N reader B src mapped covered stress
    frame inverse a z hz
  have fixed : w^k * ‖iteratedFDeriv ℝ (k+1) (A z ∘ f) z‖ ≤ V/2 :=
    funded_demand_fixed_velocity band low width reader m B paid a z hz k hk f rfl tensor (A z) price
  obtain ⟨reg,germ⟩ := fundedReturnOperator_germ site chart part N formula src mapped a z hz
  have indexed : P.field = (finiteNormalMean Finset.univ means).field :=
    name.sum_comp (fun l : Room ↦ (means l).field)
  have same : g =ᶠ[𝓝 z] (fun y ↦ A y (f y)) := by
    dsimp only [g]
    rw [indexed]
    exact germ
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have sg : ContDiffAt ℝ (k+1 : ℕ) g z :=
    (((P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hit)).of_le (by simp)
  have sf : ContDiffAt ℝ (k+1 : ℕ) (A z ∘ f) z :=
    ((A z).contDiff.contDiffAt.comp z tensor).of_le (by simp)
  have diff : (fun y ↦ (A y - A z) (f y)) =ᶠ[𝓝 z] g - (A z ∘ f) := by
    filter_upwards [same] with y hy
    change A y (f y) - A z (f y) = g y - A z (f y)
    rw [hy]
  have over : V/2 < w^k * ‖iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z‖ := by
    rw [(diff.iteratedFDeriv ℝ (k+1)).eq_of_nhds,iteratedFDeriv_sub_apply sg sf]
    let D := iteratedFDeriv ℝ (k+1) g z
    let F := iteratedFDeriv ℝ (k+1) (A z ∘ f) z
    have triangle : ‖D‖ ≤ ‖D-F‖+‖F‖ := by
      simpa only [sub_add_cancel] using norm_add_le (D-F) F
    have cmp := mul_le_mul_of_nonneg_left triangle (pow_nonneg (show 0 ≤ w from Real.sqrt_nonneg _) k)
    change V < w^k * ‖D‖ at big
    change w^k * ‖F‖ ≤ V/2 at fixed
    change V/2 < w^k * ‖D-F‖
    linarith only [cmp,big,fixed]
  refine ⟨a,z,hz,k,hk,over,?_⟩
  intro zero
  subst k
  rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at over
  have da : DifferentiableAt ℝ A z := reg.differentiableAt (by simp)
  have df : DifferentiableAt ℝ f z := tensor.differentiableAt (by simp)
  have eq : fderiv ℝ (fun y ↦ (A y - A z) (f y)) z = (fderiv ℝ A z).flip (f z) := by
    have d := da.sub (differentiableAt_const (A z))
    have sub : fderiv ℝ (fun y ↦ A y - A z) z = fderiv ℝ A z := by
      rw [fderiv_sub_const]
    apply ContinuousLinearMap.ext
    intro u
    have test := congrArg (fun T : X →L[ℝ] Y ↦ T u) (fderiv_clm_apply d df)
    change fderiv ℝ (fun y ↦ (A y - A z) (f y)) z u =
      (A z - A z) (fderiv ℝ f z u) + fderiv ℝ (fun y ↦ A y - A z) z u (f z) at test
    rw [sub_self,ContinuousLinearMap.zero_apply,zero_add,sub] at test
    exact test
  rw [eq] at over
  exact over

#print axioms funded_quadratic_motion_of_total

/-- A single live comparison. Both maps have been frozen and priced.
The two remaining derivative tests involve only variation of the same
actual response. A fourth defect must also have a low Gram witness. -/
def FundedMeasuredMotion (P : QuarticMeanField n M)
    (K : idx → X → X → X → ℝ) (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  let d := nativeGridFeedbackDepth n r
  let G₀ := quarticFeedbackBase m d 0
  let G₄ := quarticFeedbackBase m d 2
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₀, ∃ u v : X,
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  FundedQuadraticMotion site chart part N r m τ cost ∨
  (¬ Nonempty (FundedFourthPlacement site r m cost P.field) ∧
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄, blockExponent r * (k:ℝ) < 67/400 ∧
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (P.field ∘ ((site.chart a).symm : X → M)) z‖
      (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) < (2:ℝ)^G₄*c*c) ∧
    ¬ FundedTotalVelocity site P r m τ cost ∧
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let K := fundedRoomResidual site part owner N (fundedNegativeGram P)
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
      let A := fundedReturnOperator site chart part N a
      let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
      L₂/2 < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
        (fun y ↦ (A y - A z) (f y)) z‖) ∧
      (k = 0 → L₂/2 < ((d+3:ℕ):ℝ) * ‖(fderiv ℝ A z).flip (f z)‖)) ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖))

end FundedFirstMotion
end CriticalEmbedding.Convergence
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 220000

variable {n d : ℕ}
local notation "X" => CriticalEmbedding.E n

/-- A positive entry cap determined before selecting a reached state.
The same cap works at all smaller widths and all orders through m. -/
def fundedTangentLimit (r m : ℕ) (L α : ℝ) (ha : 0 < α) : {t : ℝ // 0 < t} :=
  let K := (2:ℝ)^(m+1) * max L 1
  ⟨fixedSourceThreshold K (blockExponent r / 2) (α / 4),
    (fixedSourceThreshold_spec (show 0 ≤ K from mul_nonneg (by positivity)
      (zero_le_one.trans (le_max_right _ _)))
      (half_pos (blockExponent_pos r)) (by positivity)).1⟩

theorem fundedTangentLimit_spec (r m : ℕ) {L α h w : ℝ} (ha : 0 < α)
    (hp : 0 < h) (cap : h ≤ (fundedTangentLimit r m L α ha : ℝ))
    (wide : w ≤ Real.sqrt (h^(blockExponent r))) :
    w * ((2:ℝ)^(m+1) * max L 1) ≤ α / 4 := by
  let K := (2:ℝ)^(m+1) * max L 1
  have nn : 0 ≤ K := mul_nonneg (by positivity) (zero_le_one.trans (le_max_right _ _))
  have price := (fixedSourceThreshold_spec nn (half_pos (blockExponent_pos r))
    (show 0 < α / 4 from by positivity)).2.2 h 1 hp cap zero_lt_one le_rfl 1 le_rfl K nn le_rfl
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show blockExponent r * (1/2:ℝ) =
    blockExponent r / 2 by ring] at wide
  exact (mul_le_mul_of_nonneg_right wide nn).trans (by simpa only [one_mul,pow_one] using price)

/-- At a first failing order of the moving part, all lower derivatives of
the total normal field have already been paid by the fixed and moving parts.
The total value is included explicitly. -/
theorem funded_tangent_sum_paid (T : X → X →L[ℝ] E d) (Z : X → E d) (z : X)
    {m k : ℕ} (hk : k ≤ m) {w H L α : ℝ} (wp : 0 < w) (hn : 0 ≤ H) (ha : 0 < α)
    (small : w * ((2:ℝ)^(m+1) * max L 1) ≤ α / 4)
    (base : ∀ j ≤ m, w^j * ‖iteratedFDeriv ℝ (j+1) T z‖ ≤ max L 1)
    (low : ∀ i ≤ k, w^i * ‖iteratedFDeriv ℝ i Z z‖ ≤ w * (2*H)) :
    w^k * (fundedTangentJetSum T Z z (k+1) / α) ≤ H / 2 := by
  let B := max L 1
  have nn : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ ha).mpr
  unfold fundedTangentJetSum
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ((k+1).choose i:ℝ) * (w * (2*H)) * B := by
      apply Finset.sum_le_sum
      intro i hi
      have lt : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have step := base (k-i) (le_trans (Nat.sub_le _ _) hk)
      rw [show k+1-i = k-i+1 by omega,
        show w^k = w^i * w^(k-i) by rw [← pow_add,Nat.add_sub_of_le lt]]
      calc
        _ = ((k+1).choose i:ℝ) * (w^i * ‖iteratedFDeriv ℝ i Z z‖) *
            (w^(k-i) * ‖iteratedFDeriv ℝ (k-i+1) T z‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (low i lt) (by positivity))
          step (by positivity) (by positivity)
    _ ≤ (2:ℝ)^(k+1) * (w * (2*H)) * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) nn
      have total : (∑ i ∈ Finset.range (k+1+1), ((k+1).choose i : ℝ)) = (2:ℝ)^(k+1) := by
        exact_mod_cast Nat.sum_range_choose (k+1)
      rw [Finset.sum_range_succ] at total
      exact (le_add_of_nonneg_right (Nat.cast_nonneg ((k+1).choose (k+1)))).trans_eq total
    _ ≤ (2:ℝ)^(m+1) * (w * (2*H)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hk)) (by positivity)) nn
    _ = w * ((2:ℝ)^(m+1) * B) * (2*H) := by ring
    _ ≤ α / 4 * (2*H) := mul_le_mul_of_nonneg_right small (by positivity)
    _ = _ := by ring

/-- In the same chart and at the same point take the least failing
order. Its true normal projection already exceeds half the threshold.
No upper bound on a derivative of the moving operator is assumed. -/
theorem funded_first_normal_excess (T : X → X →L[ℝ] E d) (Z R : X → E d) (z : X)
    {m : ℕ} {w H L α : ℝ} (wp : 0 < w) (hn : 0 ≤ H) (ha : 0 < α)
    (small : w * ((2:ℝ)^(m+1) * max L 1) ≤ α / 4)
    (base : ∀ j ≤ m, w^j * ‖iteratedFDeriv ℝ (j+1) T z‖ ≤ max L 1)
    (value : ‖Z z‖ ≤ w * (2*H))
    (split : ∀ i ≤ m, w^i * ‖iteratedFDeriv ℝ (i+1) Z z‖ ≤
      w^i * ‖iteratedFDeriv ℝ (i+1) R z‖ + H)
    (normal : ∀ i ≤ m,
      let J := iteratedFDeriv ℝ (i+1) R z
      let C := fundedTangentJetSum T Z z (i+1) / α
      ‖J‖^2 ≤ C^2 + ‖(firstJetNormal (T z)).starProjection.compContinuousMultilinearMap J‖^2)
    (bad : ∃ k ≤ m, H < w^k * ‖iteratedFDeriv ℝ (k+1) R z‖) :
    ∃ k ≤ m, (∀ i < k, w^i * ‖iteratedFDeriv ℝ (i+1) R z‖ ≤ H) ∧
      H < w^k * ‖iteratedFDeriv ℝ (k+1) R z‖ ∧
      H / 2 < w^k * ‖(firstJetNormal (T z)).starProjection.compContinuousMultilinearMap
        (iteratedFDeriv ℝ (k+1) R z)‖ := by
  let k := Nat.find bad
  obtain ⟨hk,high⟩ := Nat.find_spec bad
  have past (i : ℕ) (hi : i < k) : w^i * ‖iteratedFDeriv ℝ (i+1) R z‖ ≤ H :=
    le_of_not_gt (fun large ↦ Nat.find_min bad hi ⟨hi.le.trans hk,large⟩)
  refine ⟨k,hk,past,high,?_⟩
  have low (i : ℕ) (hi : i ≤ k) : w^i * ‖iteratedFDeriv ℝ i Z z‖ ≤ w * (2*H) := by
    cases i with
    | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value
    | succ j =>
      have lt : j < k := hi
      have step := (split j (lt.le.trans hk)).trans (add_le_add (past j lt) le_rfl)
      rw [pow_succ',mul_assoc,two_mul]
      exact mul_le_mul_of_nonneg_left step wp.le
  let J := iteratedFDeriv ℝ (k+1) R z
  let C := fundedTangentJetSum T Z z (k+1) / α
  let D := ‖(firstJetNormal (T z)).starProjection.compContinuousMultilinearMap J‖
  have price : w^k * C ≤ H / 2 := funded_tangent_sum_paid T Z z hk wp hn ha small base low
  have nn : 0 ≤ C := by
    unfold C fundedTangentJetSum
    exact div_nonneg (Finset.sum_nonneg (fun i _ ↦ by positivity)) ha.le
  have hd : 0 ≤ D := norm_nonneg _
  have above : H^2 < (w^k * ‖J‖)^2 := (sq_lt_sq₀ hn (by positivity)).mpr high
  by_contra! blocked
  have insufficient : (w^k * ‖J‖)^2 ≤ (H/2)^2 + (H/2)^2 := by
    calc
      _ ≤ (w^k*C)^2 + (w^k*D)^2 := by
        rw [mul_pow,mul_pow,mul_pow,← mul_add]
        exact mul_le_mul_of_nonneg_left (normal k hk) (sq_nonneg _)
      _ ≤ _ := add_le_add (pow_le_pow_left₀ (by positivity) price 2)
        (pow_le_pow_left₀ (mul_nonneg (pow_nonneg wp.le _) hd) blocked 2)
  nlinarith only [above,insufficient,sq_nonneg H]

#print axioms fundedTangentLimit_spec
#print axioms funded_tangent_sum_paid
#print axioms funded_first_normal_excess

@[reducible] private local instance fundedTangentFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTangentFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- Both widths are charged from the one coarse band. The zeroth
demand jet uses exactly the same quote as the fixed velocity. -/
theorem FundedBandRows.funded_tangent_base
    {site : Site} {r order : ℕ} {pars : PhysicalFeedbackParameters n r}
    {cost : NativeGridSeedCosts} {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas pars cost order L tol site)
    (low : (tol:ℝ) ≤ (cost.determinant 0:ℝ)) (m : ℕ) (a : idx) (z : X)
    (hit : z ∈ site.obs a) :
    let T := fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M))
    ‖chartTensorField (site.chart a) site.demand.val z‖ ≤ fundedDemandJetQuote site.atlas r m ∧
    ∀ w : ℝ, 0 ≤ w → w ≤ Real.sqrt (site.amplitude^(blockExponent r)) →
      ∀ j : ℕ, j+1 ≤ order → w^j * ‖iteratedFDeriv ℝ (j+1) T z‖ ≤ max L 1 := by
  intro T
  let Δ := (cost.determinant 0:ℝ)⁻¹
  have hp := (cost.determinant 0).2
  have loss : 0 ≤ pars.detLoss :=
    add_nonneg pars.eta_pos.le (mul_nonneg (by positivity) pars.beta_pos.le)
  have reserve : site.amplitude^pars.detLoss ≤ (cost.determinant 0:ℝ)*Δ :=
    (Real.rpow_le_one site.positive.le site.small loss).trans_eq (mul_inv_cancel₀ hp.ne').symm
  have limit : (tol:ℝ)*Δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right low (inv_nonneg.mpr hp.le)).trans_eq (mul_inv_cancel₀ hp.ne')
  have info := (band 0 Δ reserve (blockExponent r) (Or.inl rfl)).2 a z hit
  constructor
  · let d₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using info.2.2 d₀ 0 (Nat.zero_le _)
  intro w hw wide j hj
  let f := nativePosition (site.reference ∘ ((site.atlas.chart a).symm : X → M))
    (site.center a) site.scale
  let shift := (site.scale:ℝ)⁻¹ • site.reference ((site.atlas.chart a).symm (site.center a))
  have centered : f = fun y ↦ site.G ((site.chart a).symm y) - shift := by
    funext y
    exact smul_sub _ _ _
  have eq : fderiv ℝ f = T := by
    funext y
    rw [centered,fderiv_sub_const] <;> rfl
  rw [← eq]
  by_cases zero : j = 0
  · subst j
    rw [pow_zero,one_mul]
    exact (info.1 1 (by norm_num)).trans (le_max_left _ _)
  have measured := info.2.1 j (by omega) hj
  change Real.sqrt (site.amplitude^(blockExponent r))^j *
    ‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ f)) z‖ ≤ _ at measured
  rw [norm_iteratedFDeriv_fderiv] at measured
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw wide j) (norm_nonneg _)).trans
    (measured.trans ((pow_le_one₀ (mul_nonneg tol.2.le (inv_nonneg.mpr hp.le))
      limit).trans (le_max_right _ _)))

#print axioms FundedBandRows.funded_tangent_base

variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))

/-- Common quadratic and fourth-order reduction. Transfer an actual
overrun of the moving part to its true normal projection. -/
theorem fundedReturnOperator_first_normal
    {r order : ℕ} {pars : PhysicalFeedbackParameters n r}
    {cost : NativeGridSeedCosts} {L : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas pars cost order L tol site)
    (low : (tol:ℝ) ≤ (cost.determinant 0:ℝ))
    {T : SymmetricTensorSection (I:=IM) (M:=M)} {returned : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner N T returned)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a) {α : ℝ} (ha : 0 < α)
    (lower : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    {m : ℕ} (enough : m+1 ≤ order)
    (cap : site.amplitude ≤ (fundedTangentLimit r m L α ha : ℝ))
    {w H : ℝ} (wp : 0 < w) (wide : w ≤ Real.sqrt (site.amplitude^(blockExponent r))) (hn : 0 ≤ H)
    (reg : ContDiffAt ℝ ∞ (chartTensorField (site.chart a) T.val) z) :
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) T.val
    let R := fun y ↦ (A y - A z) (f y)
    let B := fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z
    ‖A z (f z)‖ ≤ w * (2*H) →
    (∀ i ≤ m, w^i * ‖iteratedFDeriv ℝ (i+1) (A z ∘ f) z‖ ≤ H) →
    (∃ k ≤ m, H < w^k * ‖iteratedFDeriv ℝ (k+1) R z‖) →
    ∃ k ≤ m, (∀ i < k, w^i * ‖iteratedFDeriv ℝ (i+1) R z‖ ≤ H) ∧
      H < w^k * ‖iteratedFDeriv ℝ (k+1) R z‖ ∧
      H / 2 < w^k * ‖(firstJetNormal B).starProjection.compContinuousMultilinearMap
        (iteratedFDeriv ℝ (k+1) R z)‖ := by
  intro A f R B value fixed bad
  let e := site.chart a
  let Q := finiteNormalMean Finset.univ returned
  let Z := Q.field ∘ (e.symm : X → M)
  let J := fderiv ℝ (site.G ∘ (e.symm : X → M))
  obtain ⟨da,same⟩ := fundedReturnOperator_germ site chart part N formula src mapped a z hz
  have base := (band.funded_tangent_base low 0 a z hz).2 w wp.le wide
  refine funded_first_normal_excess J Z R z wp hn ha
    (fundedTangentLimit_spec r m ha site.positive cap wide)
    (fun i hi ↦ base i ((Nat.succ_le_succ hi).trans enough)) ?_ ?_ ?_ bad
  · have atPoint : Z z = A z (f z) := same.eq_of_nhds
    rw [atPoint]
    exact value
  · intro i hi
    have split : Z =ᶠ[𝓝 z] R + (A z ∘ f) := by
      filter_upwards [same] with y hy
      change Z y = A y (f y) at hy
      change Z y = (A y - A z) (f y) + A z (f y)
      rw [hy,ContinuousLinearMap.sub_apply,sub_add_cancel]
    have dr : ContDiffAt ℝ (i+1:ℕ) R z :=
      ((da.sub (contDiffAt_const (c:=A z))).clm_apply reg).of_le (by simp)
    have df : ContDiffAt ℝ (i+1:ℕ) (A z ∘ f) z :=
      ((A z).contDiff.contDiffAt.comp z reg).of_le (by simp)
    rw [(split.iteratedFDeriv ℝ (i+1)).eq_of_nhds,iteratedFDeriv_add_apply dr df]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg wp.le _)).trans
      ((mul_add _ _ _).le.trans (add_le_add le_rfl (fixed i hi)))
  intro i _
  exact (fundedReturnOperator_motion_jets site chart part N formula src mapped a z hz
    ha lower (i+1) (reg.of_le (by simp))).2

#print axioms fundedReturnOperator_first_normal
/-- In the quadratic branch any excess of the moving term persists in
a genuine normal jet at the same observer and point. The first failing
order may decrease, but remains inside the original grade. -/
theorem funded_quadratic_normal_excess
    {r order : ℕ} {pars : PhysicalFeedbackParameters n r} {cost : NativeGridSeedCosts}
    {L α : ℝ} {tol : {t : ℝ // 0 < t}}
    (band : FundedBandRows site.atlas pars cost.buffered order L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (width : site.exponent = blockExponent r + 2*pars.β)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (m : ℕ) (B : ℝ)
    (paid : fundedQuadraticPrice site.atlas reader r m B ≤ ((cost.mean 0).coefficient:ℝ))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = reader)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (smooth : ∀ a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target)
    (means : Room → QuarticMeanField n M)
    (formula : FundedOwnerFormula site part owner N site.demand means)
    (ha : 0 < α) (lower : ∀ a z, z ∈ site.obs a →
      ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    (enough : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 ≤ order)
    (cap : site.amplitude ≤ (fundedTangentLimit r
        (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2) L α ha : ℝ))
    (bad : FundedQuadraticMotion site chart part N r m (pars.β+pars.η) cost) :
    let w := Real.sqrt (site.amplitude^(blockExponent r))
    let V := (cost.mean 0).value site.amplitude site.δ (pars.β+pars.η) 1
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2,
      let A := fundedReturnOperator site chart part N a
      let f := chartTensorField (site.chart a) site.demand.val
      let J := iteratedFDeriv ℝ (k+1) (fun y ↦ (A y - A z) (f y)) z
      let T := fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z
      V / 2 < w^k * ‖J‖ ∧
      V / 4 < w^k * ‖(firstJetNormal T).starProjection.compContinuousMultilinearMap J‖ := by
  intro w V
  obtain ⟨a,z,hz,k,hk,high,_⟩ := bad
  let A := fundedReturnOperator site chart part N a
  let e := site.chart a
  let f := chartTensorField e site.demand.val
  let d₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have reg : ContDiffAt ℝ ∞ f z := (smooth a).contDiffAt (e.open_target.mem_nhds hit)
  have hp := site.positive
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dp : 0 < site.δ := Real.rpow_pos_of_pos hp _
  have d1 : site.δ ≤ 1 := Real.rpow_le_one hp.le site.small site.exponent_nonneg
  have wide : site.δ ≤ w := by
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp site.small
    linarith only [width,pars.beta_pos,site.exponent_nonneg]
  have nn : 0 ≤ V := (cost.mean 0).value_nonneg hp.le dp.le _ _
  have price := fundedReturnOperator_bound site chart part N reader B src mapped covered stress
    frame inverse a z hz
  have quote : ‖f z‖ ≤ fundedDemandJetQuote site.atlas r m :=
    (band.funded_tangent_base low m a z hz).1
  have locked : 2 * ‖A z (f z)‖ ≤ fundedQuadraticPrice site.atlas reader r m B :=
    mul_le_mul_of_nonneg_left (((A z).le_opNorm _).trans (mul_le_mul price quote
      (norm_nonneg _) ((norm_nonneg _).trans price))) (by norm_num)
  have coarse : ((cost.mean 0).coefficient:ℝ) ≤ w * V :=
    funded_coarse_price (cost.mean 0) hp site.small dp d1 wide
      (add_nonneg pars.beta_pos.le pars.eta_pos.le)
  have value : ‖A z (f z)‖ ≤ w * (2*(V/2)) := by
    linarith only [locked.trans (paid.trans coarse), norm_nonneg (A z (f z))]
  have fixed (i : ℕ) (hi : i ≤ d₀) : w^i * ‖iteratedFDeriv ℝ (i+1) (A z ∘ f) z‖ ≤ V/2 :=
    funded_demand_fixed_velocity band low width reader m B paid a z hz i hi f rfl reg (A z) price
  obtain ⟨j,hj,_,large,normal⟩ := fundedReturnOperator_first_normal site chart part N
    band low formula src mapped a z hz ha (lower a z hz) (m:=d₀) enough cap
    wp le_rfl (div_nonneg nn (by norm_num : (0:ℝ) ≤ 2)) reg value fixed ⟨k,hk,high⟩
  exact ⟨a,z,hz,j,hj,large,lt_of_eq_of_lt (by ring : V/4 = V/2/2) normal⟩

#print axioms funded_quadratic_normal_excess
end CriticalEmbedding.Convergence
end
