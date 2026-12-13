import CriticalEmbedding.Feedback.FundedFourthNormalExcess
import CriticalEmbedding.Feedback.FundedQuadraticJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedNormalEscape
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedEscapeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedEscapeFormSpace (n : ℕ) :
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

/-- Both estimates force divergence at the same coarse radius after
multiplication by the actual width. -/
def fundedDemandDenominator (ag : BufferedScalarAtlas idx n M) (r m : ℕ) : ℝ :=
  1+2*(2:ℝ)^(quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0+3) *
    fundedDemandJetQuote ag r m

theorem fundedDemandDenominator_pos (ag : BufferedScalarAtlas idx n M) (r m : ℕ) :
    0 < fundedDemandDenominator ag r m := by
  have nn : 0 ≤ fundedDemandJetQuote ag r m :=
    (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ ⊕ ℕ) ag
      (Checks.outputGrade (blockExponent r))
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0+3)).choose_spec.1
  unfold fundedDemandDenominator
  positivity

def fundedDemandJetLimit (ag : BufferedScalarAtlas idx n M) (m : ℕ) {r : ℕ}
    (pars : PhysicalFeedbackParameters n r) (price : ℝ≥0) : {t : ℝ // 0 < t} :=
  let K := (price:ℝ)*fundedDemandDenominator ag r m
  ⟨fixedSourceThreshold K pars.β 1,
    (fixedSourceThreshold_spec (mul_nonneg price.2 (fundedDemandDenominator_pos ag r m).le)
      pars.beta_pos zero_lt_one).1⟩

theorem funded_quadratic_common_scale (ag : BufferedScalarAtlas idx n M) (m : ℕ) {r : ℕ}
    (pars : PhysicalFeedbackParameters n r) (price : ℝ≥0)
    {h x R : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (cut : h ≤ (fundedDemandJetLimit ag m pars price:ℝ))
    (width : x = blockExponent r + 2*pars.β)
    (seed : ForcingSeedRate) (unit : 1 ≤ (seed.coefficient:ℝ))
    (high : (seed.coefficient:ℝ) *
      h^(-((seed.loss:ℝ)*(pars.β+pars.η)+3*x/2-blockExponent r/2)) /
        fundedDemandDenominator ag r m < R) : (price:ℝ) < h^x * R := by
  let D := fundedDemandDenominator ag r m
  let loss := (seed.loss:ℝ)*(pars.β+pars.η)
  have dp : 0 < D := fundedDemandDenominator_pos ag r m
  have nn := mul_nonneg price.2 dp.le
  have paid : (price:ℝ)*D*h^pars.β ≤ 1 := by
    have quote := fixedSourceThreshold_spec nn pars.beta_pos zero_lt_one
    simpa only [one_mul,pow_one,mul_comm] using
      quote.2.2 h 1 hp cut zero_lt_one le_rfl 1 le_rfl ((price:ℝ)*D) nn le_rfl
  have hn : 0 ≤ loss := mul_nonneg seed.loss.2 (add_nonneg pars.beta_pos.le pars.eta_pos.le)
  have improve : h^(-(pars.β+x)) ≤ h^(-(loss+3*x/2-blockExponent r/2)) :=
    Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [width,hn])
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left high (Real.rpow_pos_of_pos hp x))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ dp).mpr
  calc
    (price:ℝ)*D = h^x * (((price:ℝ)*D*h^pars.β)*h^(-(pars.β+x))) := by
      rw [Real.rpow_neg hp.le,Real.rpow_add hp]
      have a := Real.rpow_pos_of_pos hp x
      have b := Real.rpow_pos_of_pos hp pars.β
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (paid.trans unit) improve (Real.rpow_nonneg hp.le _) seed.coefficient.2)
      (Real.rpow_nonneg hp.le _)

theorem funded_fourth_common_scale (d : ℕ) (c : ℝ) (price : ℝ≥0)
    {h x b R : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (cut : h ≤ (fundedOperatorJetLimit d c price:ℝ)) (gap : b ≤ x) (bp : 0 < b)
    (k i : ℕ)
    (high : fundedOperatorJetFloor d c h x b k i < (h^x)^i * R) :
    (price:ℝ) < h^x * (Real.sqrt (h^b)^i * R) := by
  let g := (1/160:ℝ)+x/2+(x-b/2)*((k:ℝ)+1-(i:ℝ))
  have more : (price:ℝ)*h^(-g) < (h^x)^i * R :=
    (fundedOperatorJetLimit_spec d c price hp cut x b k i).trans_lt high
  have pay : 1 ≤ h^(-g) * h^(x-(x-b/2)*(i:ℝ)) := by
    rw [← Real.rpow_add hp]
    have degree : 0 ≤ (x-b/2)*(k:ℝ) :=
      mul_nonneg (by linarith only [gap,bp]) (Nat.cast_nonneg _)
    have order : -g + (x-(x-b/2)*(i:ℝ)) ≤ 0 := by
      dsimp only [g]
      linarith only [gap,degree]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small order
  have same : (h^x)^i * h^(x-(x-b/2)*(i:ℝ)) = h^x * Real.sqrt (h^b)^i := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    ring
  calc
    _ ≤ (price:ℝ) * (h^(-g) * h^(x-(x-b/2)*(i:ℝ))) := le_mul_of_one_le_right price.2 pay
    _ < (h^x)^i * R * h^(x-(x-b/2)*(i:ℝ)) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right more (Real.rpow_pos_of_pos hp _)
    _ = _ := by rw [mul_right_comm,same,mul_assoc]

#print axioms funded_quadratic_common_scale
#print axioms funded_fourth_common_scale

/-- The operator and both orders are measured on one and the same
observation. The normal part is taken after summation. -/
def FundedNormalJet (site : Site) (A : idx → X → ChartForm X →L[ℝ] Y)
    (P : SymmetricTensorSection (I:=IM) (M:=M))
    (r d : ℕ) (s fee : ℝ) (price : ℝ≥0) : Prop :=
  ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
    let e := site.chart a
    let f := chartTensorField e P.val
    let T := fderiv ℝ (site.G ∘ (e.symm : X → M)) z
    let J := iteratedFDeriv ℝ (k+1) (fun y ↦ (A a y - A a z) (f y)) z
    fee < s^k * ‖(firstJetNormal T).starProjection.compContinuousMultilinearMap J‖ ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
      (price:ℝ) < site.δ * (Real.sqrt (site.amplitude^(blockExponent r))^i *
        ‖iteratedFDeriv ℝ i (A a) z‖)

def fundedEscapeLimit (ag : BufferedScalarAtlas idx n M) (m : ℕ) {r : ℕ}
    (pars : PhysicalFeedbackParameters n r) (cost : NativeGridSeedCosts)
    (L α : ℝ) (ha : 0 < α) (price : ℝ≥0) : {t : ℝ // 0 < t} :=
  let g₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let g₄ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
  let tangent := fundedTangentLimit r (g₀+2) L α ha
  let first := fundedDemandJetLimit ag m pars price
  let fourth := fundedOperatorJetLimit g₄ ((cost.mean 0).coefficient:ℝ) price
  ⟨min (tangent:ℝ) (min (first:ℝ) (fourth:ℝ)),lt_min tangent.2 (lt_min first.2 fourth.2)⟩

/-- At the measured response in either degree, a derivative failure
requires a normal excess and an arbitrarily expensive positive-order jet.
The other alternatives are the actual scalar kernel tests. -/
def FundedNormalEscape (site : Site) (chart : Room → idx)
    (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
    (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
    (P : QuarticMeanField n M) (K : idx → X → X → X → ℝ)
    (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) (price : ℝ≥0) : Prop :=
  let g₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let g₄ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
  let A := fundedReturnOperator site chart part N
  let w := Real.sqrt (site.amplitude^(blockExponent r))
  let V := (cost.mean 0).value site.amplitude site.δ τ 1
  let R := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P)
  let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ g₀, ∃ u v : X,
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  FundedNormalJet site A site.demand r g₀ w (V/4) price ∨
  (¬ FundedTotalVelocity site P r m τ cost ∧
    (FundedNormalJet site A (fundedNegativeGram P) r g₄ site.δ (L₂/4/((g₄+3:ℕ):ℝ)) price ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ g₄, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (R a u v) z‖)))

variable {J F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
  (means returned : Room → QuarticMeanField n M) {B : ℝ}
local notation "params" => pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "τ₀" => ((params).β + (params).η)
local notation "V₀" => (cost.mean 0).value site.amplitude site.δ τ₀ 1
local notation "A₀" => ((cost.mean 0).coefficient:ℝ)
local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
local notation "G₀" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0

theorem funded_normal_escape_of_measured
    {order : ℕ} {L α : ℝ} {tol : {t : ℝ // 0 < t}}
    (ha : 0 < α)
    (band : FundedBandRows site.atlas (params) cost.buffered order L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (paid : fundedQuadraticPrice site.atlas j r m B ≤ ((cost.mean 0).coefficient:ℝ))
    (width : site.exponent = blockExponent r + 2*(params).β)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inv : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthMotionLimit site.atlas j r m cost B:ℝ))
    (seed : 1 ≤ ((cost.mean 0).coefficient:ℝ))
    (price : ℝ≥0)
    (limit : site.amplitude ≤ (fundedEscapeLimit site.atlas m (params) cost L α ha price:ℝ))
    (lower : ∀ a z, z ∈ site.obs a → ∀ v, α * ‖v‖ ≤
      ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    (enough : G₀ + 3 ≤ order)
    (smooth : ∀ a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target)
    (P : QuarticMeanField n M)
    (formula : FundedOwnerFormula site part owner N site.demand means)
    (gram : FundedOwnerFormula site part owner N (fundedNegativeGram P) returned)
    (K : idx → X → X → X → ℝ)
    (bad : FundedMeasuredMotion site chart part N P K r m τ₀ cost) :
    FundedNormalEscape site chart part N P K r m τ₀ cost price := by
  have entry : site.amplitude ≤ (fundedTangentLimit r (G₀+2) L α ha : ℝ) :=
    limit.trans (min_le_left _ _)
  have rest : site.amplitude ≤ min (fundedDemandJetLimit site.atlas m (params) price:ℝ)
      (fundedOperatorJetLimit G₄ ((cost.mean 0).coefficient:ℝ) price:ℝ) :=
    limit.trans (min_le_right _ _)
  rcases bad with kernel | motion | ⟨_,_,quiet,last⟩
  · exact Or.inl kernel
  · obtain ⟨a,z,hz,k,hk,high,normal⟩ := funded_quadratic_normal_excess site chart part N
      band low width j m B paid src mapped covered stress frame inv smooth means formula
      ha lower enough entry motion
    obtain ⟨i,ip,ik,expensive⟩ := funded_quadratic_motion_jet site chart part N
      (m:=m) band low src mapped smooth a z hz k hk high
    refine Or.inr (Or.inl ⟨a,z,hz,k,hk,normal,i,ip,ik,?_⟩)
    exact funded_quadratic_common_scale site.atlas m (params) price site.positive site.small
      (rest.trans (min_le_left _ _)) width (cost.mean 0) seed expensive
  refine Or.inr (Or.inr ⟨quiet,?_⟩)
  rcases last with ⟨a,z,hz,k,hk,high,_⟩ | kernel
  · have smaller : G₄ ≤ G₀ := by
      obtain ⟨v,_,u⟩ := quarticFeedbackBase_values m (nativeGridFeedbackDepth n r)
      rw [v,u]
      omega
    have lastEntry := entry.trans (fundedTangentLimit_antitone r L α ha (Nat.add_le_add_right smaller 2))
    obtain ⟨t,ht,highAt,normal⟩ := funded_fourth_normal_excess j dual basis site r m
      inverse cost chart part N returned band low width src mapped covered stress frame inv
      unit cap P gram quiet a z hz ha (lower a z hz) ((Nat.add_le_add_right smaller 3).trans enough)
      lastEntry ⟨k,hk,high⟩
    obtain ⟨i,ip,it,expensive⟩ := funded_fourth_motion_jet j dual basis site r m
      inverse cost chart part N src mapped unit P quiet a z hz t ht highAt
    have cp : 0 < ((G₄+3:ℕ):ℝ) := by positivity
    refine Or.inl ⟨a,z,hz,t,ht,(div_lt_iff₀' cp).mpr normal,i,ip,it,?_⟩
    have gap : blockExponent r ≤ site.exponent := by linarith only [width,(params).beta_pos]
    exact funded_fourth_common_scale G₄ ((cost.mean 0).coefficient:ℝ) price site.positive site.small
      (rest.trans (min_le_right _ _)) gap (blockExponent_pos r) t i expensive
  exact Or.inr kernel

#print axioms funded_normal_escape_of_measured

end FundedNormalEscape
end CriticalEmbedding.Convergence
end
