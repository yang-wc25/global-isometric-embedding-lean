import CriticalEmbedding.Feedback.SpatialObserverWindow
import CriticalEmbedding.Feedback.SpatialSamplingPurchase

/-! Pay the larger observer window before choosing a kernel.

The three actual transitions of the slow velocities, the native packet
transition and the Gaussian projection are evaluated on the enlarged
window. No monotonicity of chosen chart constants is used. The overlap,
both mass factors, number of slots and all primitive losses are fixed. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

variable {n : ℕ} {M idx Test : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
  (collar : MaterialPhaseCollar ag geometry.window)

theorem observer_velocity_budget_one (m d : ℕ) :
    1 ≤ returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m d := by
  let T := ag.returnedVelocityTransition geometry.window geometry.closed geometry.inside
  let N := quarticFeedbackSourceOrder m d 0
  have large : 1 ≤ T N :=
    NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_one] using
      (ag.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside N).1)
  have term : (1:ℝ≥0) ≤ ∑ k ∈ Finset.range (N+1), (k.factorial:ℝ≥0)*(T N)^k := by
    have one := Finset.single_le_sum
      (f:=fun k : ℕ ↦ (k.factorial:ℝ≥0)*(T N)^k)
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one] using one
  have bound : 1 ≤ returnedVelocityChartPrice (T N) N :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) term)
      (one_le_pow₀ large)
  exact bound.trans (Finset.single_le_sum
    (f:=fun i : Fin 3 ↦
      let g := quarticFeedbackSourceOrder m d i
      returnedVelocityChartPrice (T g) g)
    (fun _ _ ↦ bot_le) (Finset.mem_univ (0:Fin 3)))

theorem observer_transition_budget_one (g : ℕ) :
    1 ≤ packetTransitionPrice
      (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g) g := by
  have paid := (ag.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside g).1
  have nn := zero_le_one.trans paid
  unfold packetTransitionPrice
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)

theorem observer_projection_budget_one (m : ℕ) :
    1 ≤ gaussianProjectionFactor ag geometry.window geometry.closed geometry.inside m := by
  have paid := (gaussianProjectionFactor_spec ag geometry.window geometry.closed geometry.inside m).1
  have nn := zero_le_one.trans paid
  unfold gaussianProjectionFactor
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by unfold packetTransportPrice; positivity)

def observerFactors (r : ℕ) : ℝ≥0 × ℝ≥0 :=
  let outer := collar.observerGeometry
  let m := samplingGrade r
  let d := nativeGridFeedbackDepth n r
  let g := quarticFeedbackOrder m d
  let chart := returnedVelocityAtlasBudget ag outer.window outer.closed outer.inside m d
  let packet := packetTransitionPrice (ag.integerPacketTransitionCost outer.window outer.closed outer.inside g) g
  let proj := gaussianProjectionFactor ag outer.window outer.closed outer.inside m
  (max chart packet.toNNReal,proj.toNNReal)

def SamplingPrices.observerPrimary (p : SamplingPrices Test) (r : ℕ) : SamplingPrices Test :=
  let factor := observerFactors ag geometry collar r
  {p with shape := factor.1*p.shape, projection := factor.2*p.projection}

theorem observerFactors_one (r : ℕ) :
    1 ≤ (observerFactors ag geometry collar r).1 ∧
    1 ≤ (observerFactors ag geometry collar r).2 := by
  refine ⟨(observer_velocity_budget_one ag collar.observerGeometry (samplingGrade r)
    (nativeGridFeedbackDepth n r)).trans (le_max_left _ _),?_⟩
  have big := (observer_projection_budget_one ag collar.observerGeometry (samplingGrade r)).trans
    (Real.le_coe_toNNReal _)
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_one] using big)

#print axioms observer_velocity_budget_one
#print axioms observer_transition_budget_one
#print axioms observer_projection_budget_one
#print axioms observerFactors
#print axioms SamplingPrices.observerPrimary
#print axioms observerFactors_one

/-- The two larger-window prices are paid by the inner ledger computed
from the enlarged numerical coefficients. -/
theorem SamplingPrices.observer_quoted (p : SamplingPrices Test) (r : ℕ) :
    let actual := quotedPrimary ag collar.observerGeometry r p
    let booked := quotedPrimary ag geometry r (p.observerPrimary ag geometry collar r)
    actual.1 ≤ booked.1 ∧ actual.2 ≤ booked.2 := by
  intro actual booked
  let m := samplingGrade r
  let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
  let total := spatialPrimaryTotalPrice n (p.multiplicity*p.nodes) 1 2 (p.mass*p.intensity)
  let factor := observerFactors ag geometry collar r
  let natCost := spatialPrimaryNativePrice g p.frequency p.shape
  let inner := packetTransitionPrice
    (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g) g
  let outer := collar.observerGeometry
  let tr := packetTransitionPrice (ag.integerPacketTransitionCost outer.window outer.closed outer.inside g) g
  let proj := gaussianProjectionFactor ag outer.window outer.closed outer.inside m
  have nonneg : 0 ≤ total := by unfold total spatialPrimaryTotalPrice; positivity
  have native : 0 ≤ natCost := by unfold natCost spatialPrimaryNativePrice; positivity
  have packet : tr ≤ (factor.1:ℝ) :=
    (Real.le_coe_toNNReal tr).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have scaled : spatialPrimaryNativePrice g p.frequency (factor.1*p.shape:ℝ≥0) =
      (factor.1:ℝ)*natCost := by
    unfold natCost spatialPrimaryNativePrice
    rw [NNReal.coe_mul]
    ring
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ nonneg
    change tr*natCost ≤ inner*spatialPrimaryNativePrice g p.frequency (factor.1*p.shape:ℝ≥0)
    rw [scaled]
    exact (mul_le_mul_of_nonneg_right packet native).trans
      (le_mul_of_one_le_left (mul_nonneg factor.1.2 native) (observer_transition_budget_one ag geometry g))
  · refine mul_le_mul_of_nonneg_left ?_ nonneg
    have upper : proj ≤ (factor.2:ℝ) := Real.le_coe_toNNReal _
    have rate : proj*(p.projection:ℝ) ≤ ((factor.2*p.projection:ℝ≥0):ℝ) := by
      rw [NNReal.coe_mul]
      exact mul_le_mul_of_nonneg_right upper p.projection.2
    exact rate.trans (le_mul_of_one_le_left (factor.2*p.projection).2 (observer_projection_budget_one ag geometry m))

#print axioms SamplingPrices.observer_quoted

variable [Fintype Test]

/-- The common two-band selector reads unchanged losses. The chart
velocity fee at each of the three orders is included in the true seed. -/
theorem SamplingPrices.observer_seed (p : SamplingPrices Test) (r : ℕ) (loss : SamplingLosses Test) :
    let actual := sampledSeed ag collar.observerGeometry r loss p
    let booked := sampledSeed ag geometry r loss (p.observerPrimary ag geometry collar r)
    actual.primaryCount = booked.primaryCount ∧ actual.primary.loss = booked.primary.loss ∧
    actual.primary.coefficient ≤ booked.primary.coefficient ∧
    actual.mean = booked.mean ∧ actual.meanMovement = booked.meanMovement ∧
    actual.meanError = booked.meanError ∧ actual.determinant = booked.determinant := by
  intro actual booked
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  let m := samplingGrade r
  let d := nativeGridFeedbackDepth n r
  let g := quarticFeedbackOrder m d
  let outer := collar.observerGeometry
  let src := returnedVelocityAtlasBudget ag outer.window outer.closed outer.inside m d
  let dest := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m d
  let f := (observerFactors ag geometry collar r).1
  let radius := p.mass*p.intensity
  let freq := 1+(2:ℝ≥0)^g*p.frequency
  have increase : src ≤ f := le_max_left _ _
  have one : 1 ≤ dest := observer_velocity_budget_one ag geometry m d
  have amount : src*(radius*p.shape*freq) ≤ dest*(radius*(f*p.shape)*freq) := by
    calc
      _ ≤ f*(radius*p.shape*freq) := mul_le_mul_of_nonneg_right increase bot_le
      _ = radius*(f*p.shape)*freq := by ring
      _ ≤ _ := le_mul_of_one_le_left bot_le one
  exact mul_le_mul_of_nonneg_left amount (show (0:ℝ≥0) ≤ actual.primaryCount.coefficient from bot_le)

#print axioms SamplingPrices.observer_seed

theorem SamplingPrices.observer_velocity (p : SamplingPrices Test) (r : ℕ) (loss : SamplingLosses Test)
    (site : MixedPhysicalSite Key idx n M) (outer : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U : MixedPhysicalWeight Key n M)
    (a : idx) (N : ℕ) (ell : Pos) (τ : ℝ) (z : CriticalEmbedding.E n) :
    let actual := sampledSeed site.atlas outer.observerGeometry r loss p
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let booked := sampledSeed site.atlas win r loss (p.observerPrimary site.atlas win outer r)
    ((site.onObserverWindow outer).withMaterialPhases phase wave).observedVelocityWindow
      U a N ell actual.primary τ 0 z →
    (site.withMaterialPhases phase wave).observedVelocityWindow U a N ell booked.primary τ 0 z := by
  intro actual win booked observed
  obtain ⟨O,fees,opened,mem,target,table,charge⟩ := observed
  refine ⟨O,fees,opened,mem,target,table,charge.nonneg,charge.bound.trans ?_⟩
  have bounds := SamplingPrices.observer_seed site.atlas win outer p r loss
  have eq : actual.primary.loss = booked.primary.loss := bounds.2.1
  have cmp : (actual.primary.coefficient:ℝ) ≤ (booked.primary.coefficient:ℝ) := bounds.2.2.1
  unfold ForcingSeedRate.value
  rw [eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp
    (Real.rpow_nonneg site.positive.le _)) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)

#print axioms SamplingPrices.observer_velocity

/-- Compare the actual selectors as well as their numeric inventories.
Both readings keep the three inverse rates that will be executed. -/
theorem SamplingPrices.observer_parameters
    {q : ℕ} {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F)
    (p : SamplingPrices Test) (r : ℕ) (loss : SamplingLosses Test)
    (rates : Fin 3 → MixedInverseRates) :
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag collar.observerGeometry r (samplingGrade r)
      rates (sampledSeed ag collar.observerGeometry r loss p) =
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (samplingGrade r)
      rates (sampledSeed ag geometry r loss (p.observerPrimary ag geometry collar r)) := by
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key) (Atlas₁:=idx) (codim₁:=q) (Manifold₁:=M) j dual basis r (samplingGrade r)
  · intro i
    rfl
  · exact (SamplingPrices.observer_seed ag geometry collar p r loss).2.1
  · rfl
  · intro i
    rfl

#print axioms SamplingPrices.observer_parameters

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
