import CriticalEmbedding.Feedback.FundedFourthValue
import CriticalEmbedding.Feedback.FundedFourthOperator
import CriticalEmbedding.Feedback.FundedFourthRaw

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFourthMotion
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFourthMotionFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFourthMotionFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
variable {idx J F M Room : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
  (means returned : Room → QuarticMeanField n M) {B : ℝ}
local notation "params" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

/-- The full price is chosen from the original atlas, preselected
row inverse bound, stress reader, grade and seed. -/
def fundedFourthMotionLimit (ag : BufferedScalarAtlas idx n M)
    (reader : S ≃ₗ[ℝ] SymmetricSquare X) (stage grade : ℕ) (seed : NativeGridSeedCosts)
    (bound : ℝ) : {t : ℝ // 0 < t} :=
  let d := quarticFeedbackBase grade (nativeGridFeedbackDepth n stage) 2
  let L := (1/2:ℝ)*bound*‖integerFeedbackStressRead reader‖*(fundedReturnOverlap ag)^2
  let A := ((seed.mean 0).coefficient:ℝ)
  let C := ((d+3:ℕ):ℝ)*L*(2:ℝ)^(d+3)*A*A
  ⟨fixedSourceThreshold (max 0 (2*C)) (1/80) 1,
    (fixedSourceThreshold_spec (le_max_left 0 (2*C)) (by norm_num : (0:ℝ) < 1/80) zero_lt_one).1⟩

local notation "owner" => (fun l ↦ site.chart (chart l))

/-- The paid principal term drops out. In the first derivative the
remaining term is exactly the derivative of the coefficient map on
the observed Gram value. -/
def FundedFourthMotion : Prop :=
  let name := (Fintype.equivFin Room).symm
  let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
  let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
  let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
  let K := fundedRoomResidual site part owner N (fundedNegativeGram P)
  (¬ FundedTotalVelocity site P r m ((params).β+(params).η) cost) →
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    L₂/2 < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
      (fun y ↦ (A y - A z) (f y)) z‖) ∧
    (k = 0 → L₂/2 < ((d+3:ℕ):ℝ) * ‖(fderiv ℝ A z).flip (f z)‖)) ∨
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
    ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖)

theorem funded_fourth_motion_of_total
    (contact : FundedInverseContact site part owner N j B cost means returned)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthMotionLimit site.atlas j r m cost B:ℝ))
    (width : site.exponent = blockExponent r + 2*(params).β)
    (formula :
      let name := (Fintype.equivFin Room).symm
      let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
      FundedOwnerFormula site part owner N (fundedNegativeGram P) returned)
    (bad : FundedFourthTotal j dual basis site r m inverse cost chart part N means returned) :
    FundedFourthMotion j dual basis site r m inverse cost chart part N means := by
  unfold FundedFourthMotion
  intro name P d L₂ K quiet
  rcases bad quiet with ⟨a,z,hz,k,hk,large⟩ | kernel
  · let A := fundedReturnOperator site chart part N a
    let f := chartTensorField (site.chart a) (fundedNegativeGram P).val
    let Q := finiteNormalMean Finset.univ returned
    let L := (1/2:ℝ)*B*‖integerFeedbackStressRead j‖*(fundedReturnOverlap site.atlas)^2
    let C := ((cost.mean 0).coefficient:ℝ)
    let W := ((d+3:ℕ):ℝ)*‖A z‖*(2:ℝ)^(d+3)*C*C
    let W₀ := ((d+3:ℕ):ℝ)*L*(2:ℝ)^(d+3)*C*C
    have bound : ‖A z‖ ≤ L := fundedReturnOperator_bound site chart part N j B src mapped
      covered stress frame contact.inverse a z hz
    have same : FundedOwnerFormula site part owner N (fundedNegativeGram P) returned := formula
    obtain ⟨smooth,germ⟩ := fundedReturnOperator_germ site chart part N same src mapped a z hz
    have le : W ≤ W₀ := by
      dsimp only [W,W₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
          (by positivity)) (cost.mean 0).coefficient.2) (cost.mean 0).coefficient.2
    have paid : 2*W*site.amplitude^(1/80:ℝ) ≤ (cost.meanMovement 2:ℝ) := by
      have price := fixedSourceThreshold_spec (le_max_left 0 (2*W₀))
        (by norm_num : (0:ℝ) < 1/80) zero_lt_one
      have nn : 0 ≤ 2*W := by dsimp only [W,C]; positivity
      have limit : 2*W ≤ max 0 (2*W₀) :=
        (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
      refine le_trans ?_ unit
      simpa only [one_mul,pow_one,mul_comm] using
        price.2.2 site.amplitude 1 site.positive cap zero_lt_one le_rfl 1 le_rfl (2*W) nn limit
    have split := funded_fourth_velocity_split (q:=q) site P r m cost j dual basis inverse
      quiet width a z hz k hk Q A germ large
    refine Or.inl ⟨a,z,hz,k,hk,split.resolve_left (not_lt_of_ge paid),?_⟩
    intro zero
    subst k
    rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at large
    exact (funded_fourth_velocity_zero (q:=q) site P r m cost j dual basis inverse quiet
      width a z hz Q A (smooth.differentiableAt (by simp)) germ large).resolve_left (not_lt_of_ge paid)
  exact Or.inr kernel

#print axioms funded_fourth_motion_of_total
end FundedFourthMotion
end CriticalEmbedding.Convergence
end
