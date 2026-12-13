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
