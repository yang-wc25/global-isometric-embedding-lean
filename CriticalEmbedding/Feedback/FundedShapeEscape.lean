import CriticalEmbedding.Feedback.FundedShapeMotion

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedShapeEscape
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedShapeEscapeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedShapeEscapeFormSpace (n : ℕ) :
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


/-- Keep the actual observer and degree of the velocity failure. Every
active owner, even on the boundary of its mask, has a frozen shape
component of a positive derivative of the very same aggregate operator
above the stated price. -/
def FundedShapeNormalJet (site : Site) (chart : Room → idx)
    (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
    (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
    (C : ℝ) (A : idx → X → ChartForm X →L[ℝ] Y)
    (P : SymmetricTensorSection (I:=IM) (M:=M))
    (r d : ℕ) (s fee : ℝ) (price : ℝ≥0) : Prop :=
  ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
    let e := site.chart a
    let f := chartTensorField e P.val
    let T := fderiv ℝ (site.G ∘ (e.symm : X → M)) z
    let J := iteratedFDeriv ℝ (k+1) (fun y ↦ (A a y - A a z) (f y)) z
    let x := e.symm z
    let w := Real.sqrt (site.amplitude^(blockExponent r))
    fee < s^k * ‖(firstJetNormal T).starProjection.compContinuousMultilinearMap J‖ ∧
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧ (price:ℝ) < site.δ * (w^i * ‖iteratedFDeriv ℝ i (A a) z‖)) ∧
    (∃ l, part l x ≠ 0) ∧
    ∀ l, x ∈ tsupport (part l) →
      let owner := site.chart (chart l)
      let p := owner x
      let slot := fundedShapeSlot site.slope (site.G ∘ (owner.symm : X → M)) p
      p ∈ (N l).domain ∧ ∃ b, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+1 ∧
        (price:ℝ) < site.δ * (w^i * (2*C*fundedShapeJet (slot b) (A a) z i))

def FundedShapeEscape (C : ℝ) (site : Site) (chart : Room → idx)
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
  FundedShapeNormalJet site chart part N C A site.demand r g₀ w (V/4) price ∨
  (¬ FundedTotalVelocity site P r m τ cost ∧
    (FundedShapeNormalJet site chart part N C A (fundedNegativeGram P) r g₄ site.δ (L₂/4/((g₄+3:ℕ):ℝ)) price ∨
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
  {B : ℝ}
local notation "params" => pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "τ₀" => ((params).β + (params).η)
local notation "V₀" => (cost.mean 0).value site.amplitude site.δ τ₀ 1
local notation "A₀" => ((cost.mean 0).coefficient:ℝ)
local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
local notation "G₀" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0


/-- No new threshold or chart regularity is required. In particular the
same measured escape, price and observation give the component test. -/
theorem funded_shape_escape_of_normal
    {order : ℕ} {L α : ℝ} {tol : {t : ℝ // 0 < t}}
    (ha : 0 < α)
    (band : FundedBandRows site.atlas (params) cost.buffered order L tol site)
    (low : (tol:ℝ) ≤ (cost.buffered.determinant 0:ℝ))
    (width : site.exponent = blockExponent r + 2*(params).β)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inv : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (seed : 1 ≤ ((cost.mean 0).coefficient:ℝ))
    (price : ℝ≥0)
    (limit : site.amplitude ≤ (fundedEscapeLimit site.atlas m (params) cost L α ha price:ℝ))
    (smooth : ∀ a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) site.demand.val)
      (site.chart a).target)
    (P : QuarticMeanField n M) (K : idx → X → X → X → ℝ)
    (bad : FundedNormalEscape site chart part N P K r m τ₀ cost price) :
    FundedShapeEscape (fundedShapePrice j B) site chart part N P K r m τ₀ cost price := by
  have rest : site.amplitude ≤ min (fundedDemandJetLimit site.atlas m (params) price:ℝ)
      (fundedOperatorJetLimit G₄ ((cost.mean 0).coefficient:ℝ) price:ℝ) :=
    limit.trans (min_le_right _ _)
  have active (x : M) : ∃ l, part l x ≠ 0 := by
    by_contra! off
    have zero : ∑ l, part l x = 0 := Finset.sum_eq_zero (fun l _ ↦ off l)
    exact one_ne_zero ((total x).symm.trans zero)
  have test (a : idx) (z : X) (hz : z ∈ site.obs a) :=
    funded_owner_shape_bound site chart part N j B dim imm src mapped stress frame inv a z
      (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz)
  rcases bad with kernel | motion | ⟨quiet,last⟩
  · exact Or.inl kernel
  · obtain ⟨a,z,hz,k,hk,normal,ordinary⟩ := motion
    refine Or.inr (Or.inl ⟨a,z,hz,k,hk,normal,ordinary,active _,?_⟩)
    intro l live
    obtain ⟨hp,read⟩ := test a z hz l live
    obtain ⟨b,i,ip,ik,expensive⟩ := funded_quadratic_shape_jet site chart part N
      (m:=m) (cost:=cost) band low src mapped smooth a z hz k hk read normal
    refine ⟨hp,b,i,ip,ik,?_⟩
    exact funded_quadratic_common_scale site.atlas m (params) price site.positive site.small
      (rest.trans (min_le_left _ _)) width (cost.mean 0) seed expensive
  refine Or.inr (Or.inr ⟨quiet,?_⟩)
  rcases last with motion | kernel
  · obtain ⟨a,z,hz,k,hk,normal,ordinary⟩ := motion
    refine Or.inl ⟨a,z,hz,k,hk,normal,ordinary,active _,?_⟩
    intro l live
    obtain ⟨hp,read⟩ := test a z hz l live
    have cp : 0 < ((G₄+3:ℕ):ℝ) := by positivity
    obtain ⟨b,i,ip,ik,expensive⟩ := funded_fourth_shape_jet j dual basis site r m inverse cost
      chart part N src mapped unit P quiet a z hz k read hk ((div_lt_iff₀' cp).mp normal)
    refine ⟨hp,b,i,ip,ik,?_⟩
    have gap : blockExponent r ≤ site.exponent := by linarith only [width,(params).beta_pos]
    exact funded_fourth_common_scale G₄ ((cost.mean 0).coefficient:ℝ) price site.positive site.small
      (rest.trans (min_le_right _ _)) gap (blockExponent_pos r) k i expensive
  exact Or.inr kernel

#print axioms funded_shape_escape_of_normal
end FundedShapeEscape
end CriticalEmbedding.Convergence
end
