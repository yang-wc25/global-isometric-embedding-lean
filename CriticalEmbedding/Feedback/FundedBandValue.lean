import CriticalEmbedding.Feedback.SelectedGridFailure

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedBandValue
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.FirstJetClass
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedBandValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedBandValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

/-- The atlas and stage alone determine the order-zero demand price. -/
def fundedBandValue (ag : BufferedScalarAtlas idx n M) (r : ℕ) : ℝ :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key) ag
    (Checks.outputGrade (blockExponent r)) 0).choose

theorem fundedBandValue_nonneg (ag : BufferedScalarAtlas idx n M) (r : ℕ) :
    0 ≤ fundedBandValue ag r :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=Key) ag
    (Checks.outputGrade (blockExponent r)) 0).choose_spec.1

/-- At order zero the determinant and both width factors cancel. This
also works when the band receipt was purchased at the buffered costs. -/
theorem FundedBandRows.value
    {ag : BufferedScalarAtlas idx n M} {P : PhysicalFeedbackParameters n r}
    {cost : NativeGridSeedCosts} {N : ℕ} {L : ℝ} {tol : {v : ℝ // 0 < v}}
    {site : MixedPhysicalSite Key idx n M}
    (rows : FundedBandRows ag P cost N L tol site) (i : idx) (z : X) (hz : z ∈ site.obs i) :
    ‖chartTensorField (site.chart i) site.demand.val z‖ ≤ fundedBandValue ag r := by
  let Δ := site.amplitude^P.detLoss / (cost.determinant 0:ℝ)
  have reserve : site.amplitude^P.detLoss ≤ (cost.determinant 0:ℝ)*Δ := by
    exact le_of_eq ((mul_comm (cost.determinant 0:ℝ) Δ).trans
      (div_mul_cancel₀ _ (cost.determinant 0).2.ne')).symm
  have jet := ((rows 0 Δ reserve (blockExponent r) (Or.inl rfl)).2 i z hz).2.2 0 0 le_rfl
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,fundedBandValue] using jet

theorem FundedAllMeansPaid.first_movement
    {m k : ℕ} {cost : NativeGridSeedCosts} (paid : FundedAllMeansPaid (n:=n) r m k cost) :
    (k:ℝ) ≤ (cost.meanMovement 0:ℝ) := by
  have lifted : ((k:ℝ≥0):ℝ) ≤ (cost.meanMovement 0:ℝ) := (paid.2.1 0).1
  simpa only [NNReal.coe_natCast] using lifted

/-- Set this number using the original atlas, layer and stress coordinates,
before pricing or choosing an execution. -/
def fundedOwnerPrice {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (ag : BufferedScalarAtlas idx n M) (j : S ≃ₗ[ℝ] SymmetricSquare X) (r : ℕ) (B : ℝ) : ℝ :=
  1/2 * 1 * B * (‖integerFeedbackStressRead j‖ * fundedBandValue ag r)

/-- No dependence on the number of rooms or the derivatives of their
masks is needed for the zeroth order displacement. -/
theorem fundedOwnerPrice_covers
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {m k : ℕ} {B : ℝ} {cost : NativeGridSeedCosts} {pars : PhysicalFeedbackParameters n r}
    {N : ℕ} {L : ℝ} {tol : {v : ℝ // 0 < v}}
    {site : MixedPhysicalSite Key idx n M}
    (band : FundedBandRows ag pars cost.buffered N L tol site)
    (paid : FundedAllMeansPaid (n:=n) r m k cost) (reserve : fundedOwnerPrice ag j r B ≤ (k:ℝ))
    (i : idx) (p : X) (hp : p ∈ site.obs i) (hB : 0 ≤ B)
    {A : ℝ} (frame : A ≤ 1) :
    1/2 * A * B * (‖integerFeedbackStressRead j‖ * ‖chartTensorField (site.chart i) site.demand.val p‖) ≤
      (cost.meanMovement 0:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-3/2:ℝ) := by
  have widens (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (y : ℝ) (hy : y ≤ 0) : 1 ≤ x^y := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hx hx1 hy
  have a := widens _ site.positive site.small (-(1/40:ℝ)) (by norm_num)
  have d := widens site.δ (Real.rpow_pos_of_pos site.positive _)
    (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg) (-3/2:ℝ) (by norm_num)
  have nn : 0 ≤ (cost.meanMovement 0:ℝ) := (cost.meanMovement 0).property
  calc
    _ ≤ fundedOwnerPrice ag j r B :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left frame (by norm_num : 0 ≤ (1/2:ℝ))) hB)
        (mul_le_mul_of_nonneg_left (band.value i p hp) (norm_nonneg _)) (by positivity) (by positivity)
    _ ≤ (cost.meanMovement 0:ℝ) := reserve.trans paid.first_movement
    _ ≤ (cost.meanMovement 0:ℝ)*site.amplitude^(-(1/40:ℝ)) := le_mul_of_one_le_right nn a
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg nn (zero_le_one.trans a)) d

#print axioms fundedOwnerPrice_covers

#print axioms FundedBandRows.value
end FundedBandValue
end CriticalEmbedding.Convergence
end
