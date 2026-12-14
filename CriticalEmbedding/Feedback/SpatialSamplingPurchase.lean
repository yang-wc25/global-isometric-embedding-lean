import CriticalEmbedding.Feedback.SpatialBookPurchase
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-! Elect the finite orders from the losses. Only after that election
do the number of quadrature nodes, the Gaussian and normal prices,
the three inverses and the desired precision enter the book.
All the resulting stage ceilings precede the physical installation. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

/-- Only losses and target exponents are read by the order election. -/
structure SamplingLosses (Test : Type*) where
  dimension : Test → ℕ
  exponent : Test → Pos
  secondLoss : ℝ≥0
  oldGain : Pos
  fineExtra : ℝ
  tailGoal : ℝ
  momentGoal : ℝ

structure SamplingOrders where
  moment : ℕ
  width : ℕ
  angle : ℕ
  space : ℕ
  tail : ℕ

/-- Numerical prices at the elected orders. No chart center, map,
state, physical mesh or sample is a component of these inputs. -/
structure SamplingPrices (Test : Type*) where
  inverse : Fin 3 → MixedInverseRates
  kernel : Fin 3 → MaterialGridKernelCosts
  determinant : Fin 3 → Pos
  source : ℝ≥0
  position : ℝ≥0
  velocity : ℝ≥0
  second : ℝ≥0
  movement : Fin 3 → ℝ≥0
  comparison : Fin 3 → ℝ≥0
  multiplicity : ℕ
  nodes : ℕ
  mass : ℝ≥0
  intensity : ℝ≥0
  shape : ℝ≥0
  frequency : ℝ≥0
  projection : ℝ≥0
  ordinary : Test → ℝ≥0
  angular : Test → ℝ≥0
  dependence : Test → ℝ≥0
  target : Pos
  allowance : Pos

variable {Test : Type*} [Fintype Test] {n q : ℕ}

def SamplingOrders.Covers (o : SamplingOrders) (loss : SamplingLosses Test)
    {r : ℕ} (P : PhysicalFeedbackParameters n r) : Prop :=
  let fine := 1/8 + 3*blockExponent r + loss.fineExtra
  let both := max (1+1/8:ℝ) fine
  0 < o.moment ∧ loss.momentGoal < ((o.moment+1:ℕ):ℝ)*P.β ∧
  (1+1/8:ℝ) < ((o.width+1:ℕ):ℝ)*(loss.oldGain:ℝ) ∧
  fine < ((o.width+1:ℕ):ℝ)*P.β ∧
  both < ((o.angle+1:ℕ):ℝ)*P.β ∧
  both < (o.space:ℝ)*P.β ∧ loss.tailGoal < (o.tail:ℝ)*P.β

theorem exists_sampling_orders (loss : SamplingLosses Test)
    {r : ℕ} (P : PhysicalFeedbackParameters n r) :
    ∃ o : SamplingOrders, o.Covers loss P := by
  obtain ⟨Q,angle,space,tail,paid⟩ :=
    exists_paper_sampling_orders P loss.oldGain loss.oldGain.2 loss.fineExtra loss.tailGoal
  obtain ⟨d,large⟩ := exists_nat_gt (max 0 (loss.momentGoal/P.β))
  have pos : (0:ℝ) < d := (le_max_left _ _).trans_lt large
  have high : loss.momentGoal < (d:ℝ)*P.β :=
    (div_lt_iff₀ P.beta_pos).mp ((le_max_right _ _).trans_lt large)
  have natPos : 0 < d := by exact_mod_cast pos
  refine ⟨⟨d,Q,angle,space,tail⟩,natPos,?_,paid⟩
  change loss.momentGoal < ((d+1:ℕ):ℝ)*P.β
  exact high.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ d)) P.beta_pos.le)

def samplingGrade (r : ℕ) : ℕ := Convergence.Checks.outputGrade (blockExponent (r+1))

def firstMeanOrder (n r : ℕ) : ℕ :=
  quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc

/-- Primary and mask fields are overwritten by the physical purchases.
The first mean has zero loss. The full loss of the second mean is
preserved even for zero coefficient. -/
def SamplingLosses.seed (loss : SamplingLosses Test) (det : Fin 3 → Pos) (second : ℝ≥0)
    (move compare : Fin 3 → ℝ≥0) : NativeGridSeedCosts where
  mask := fun _ ↦ ForcingSeedRate.fixed 0
  primary := ForcingSeedRate.fixed 0
  primaryCount := ForcingSeedRate.fixed 0
  mean := fun i ↦ if i = 0 then ForcingSeedRate.fixed 0 else ⟨second,loss.secondLoss⟩
  chart := fun _ ↦ 0
  determinant := det
  meanMovement := move
  meanError := fun i ↦ max 3 (compare i)

def normalPurchase (n r : ℕ) (loss : SamplingLosses Test)
    (price : SamplingPrices Test) : NativeGridSeedCosts :=
  let base := loss.seed price.determinant price.second price.movement price.comparison
  let initial := originalFirstMeanSeedCosts base (firstMeanOrder n r)
    price.source price.position price.velocity
  initial.reserveFourthNormalMovement n r (samplingGrade r)

theorem normalPurchase_paid (n r : ℕ) (loss : SamplingLosses Test) (price : SamplingPrices Test) :
    let cost := normalPurchase n r loss price
    let coeff := (cost.mean 0).coefficient
    let movement := ((firstMeanOrder n r+3:ℕ):ℝ≥0)*coeff
    (cost.mean 0).loss = 0 ∧ (cost.mean 1).loss = loss.secondLoss ∧
    price.source ≤ coeff ∧ price.position ≤ coeff ∧ price.velocity ≤ coeff ∧
    movement ≤ cost.meanMovement 0 ∧ movement ≤ cost.meanMovement 2 ∧
    (∀ i, price.movement i ≤ cost.meanMovement i) ∧
    (∀ i, price.comparison i ≤ cost.meanError i) ∧
    (∀ ε : ℝ, ε ≤ 1 → 2*ε+ε ≤ (cost.meanError 0:ℝ)) ∧ cost.determinant = price.determinant := by
  intro cost coeff movement
  let base := loss.seed price.determinant price.second price.movement price.comparison
  let initial := originalFirstMeanSeedCosts base (firstMeanOrder n r)
    price.source price.position price.velocity
  have paid := originalFirstMeanSeedCosts_paid base (firstMeanOrder n r)
    price.source price.position price.velocity
  refine ⟨rfl,rfl,paid.1,paid.2.1,paid.2.2.1,paid.2.2.2.1,le_max_right _ _,?_,
    fun _ ↦ le_max_right _ _,?_,rfl⟩
  · intro i
    have prior : price.movement i ≤ initial.meanMovement i := paid.2.2.2.2.2.1 i
    by_cases last : i = 2
    · subst i
      exact prior.trans (le_max_left _ _)
    · change price.movement i ≤
        (if i = 2 then max (initial.meanMovement 2) movement else initial.meanMovement i)
      rw [if_neg last]
      exact prior
  · intro ε small
    have lower : (3:ℝ≥0) ≤ cost.meanError 0 := le_max_left _ _
    have real : (3:ℝ) ≤ (cost.meanError 0:ℝ) := by exact_mod_cast lower
    exact (show 2*ε+ε ≤ (3:ℝ) by linarith only [small]).trans real

variable {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

def sampledSeed (r : ℕ) (loss : SamplingLosses Test) (price : SamplingPrices Test) :
    NativeGridSeedCosts :=
  calibratedSpatialMomentGaussianSeedCosts (normalPurchase n r loss price) ag geometry r
    (samplingGrade r) price.multiplicity price.nodes loss.dimension loss.exponent
    price.mass price.intensity price.shape price.frequency

/-- Only the four losses are used here. The placeholder coefficients
are erased by the equality with the actual selector below. -/
def earlySampling (r : ℕ) (loss : SamplingLosses Test) : PhysicalFeedbackParameters n r :=
  let one : Pos := ⟨1,zero_lt_one⟩
  let raw := loss.seed (fun _ ↦ one) 0 (fun _ ↦ 0) (fun _ ↦ 0)
  let seed := calibratedSpatialMomentGaussianSeedCosts raw ag geometry r (samplingGrade r)
    1 1 loss.dimension loss.exponent 1 1 1 1
  pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (samplingGrade r)
    (fun _ ↦ ⟨1,1,1,1,1,1,1,one,1⟩) seed

theorem earlySampling_eq (r : ℕ) (loss : SamplingLosses Test) (price : SamplingPrices Test) :
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (samplingGrade r)
      (fun i ↦ MaterialGridKernelCosts.rates basis (price.inverse i))
      (sampledSeed ag geometry r loss price) =
    earlySampling (q:=q) j dual basis ag geometry r loss := by
  dsimp only [earlySampling,pricedGridParameters]
  apply original_native_grid_parameters_of_losses
    (Key₁:=Key) (Atlas₁:=idx) (codim₁:=q) (Manifold₁:=M) j dual basis r (samplingGrade r)
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    fin_cases i <;> rfl

/-- Charge exactly the transition and projection used by the physical
counted-atom construction. -/
def quotedPrimary (r : ℕ) (price : SamplingPrices Test) : ℝ × ℝ :=
  let m := samplingGrade r
  let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
  let total := spatialPrimaryTotalPrice n (price.multiplicity*price.nodes) 1 2
    (price.mass*price.intensity)
  let T := ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g
  let R := gaussianProjectionFactor ag geometry.window geometry.closed geometry.inside m
  (total*(packetTransitionPrice T g * spatialPrimaryNativePrice g price.frequency price.shape),
    total*(R*price.projection))

theorem quotedPrimary_nonneg (r : ℕ) (price : SamplingPrices Test) :
    0 ≤ (quotedPrimary ag geometry r price).1 ∧ 0 ≤ (quotedPrimary ag geometry r price).2 := by
  let m := samplingGrade r
  let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
  have transition : 0 ≤ ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g :=
    zero_le_one.trans (ag.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside g).1
  have projection := (gaussianProjectionFactor_spec ag geometry.window geometry.closed geometry.inside m).2.1
  have total : 0 ≤ spatialPrimaryTotalPrice n (price.multiplicity*price.nodes) 1 2
      (price.mass*price.intensity) := by unfold spatialPrimaryTotalPrice; positivity
  have tr : 0 ≤ packetTransitionPrice
      (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g) g := by
    unfold packetTransitionPrice
    positivity
  have native : 0 ≤ spatialPrimaryNativePrice g price.frequency price.shape := by
    unfold spatialPrimaryNativePrice
    positivity
  exact ⟨mul_nonneg total (mul_nonneg tr native),
    mul_nonneg total (mul_nonneg projection price.projection.2)⟩

def samplingQuote (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test) :
    SpatialGridPriceBook where
  primaryK := fun r ↦ (quotedPrimary ag geometry r (price r)).1.toNNReal
  primaryFee := fun r ↦ (quotedPrimary ag geometry r (price r)).2.toNNReal
  inverse := fun r ↦ (price r).inverse
  kernel := fun r ↦ (price r).kernel
  seed := fun r ↦ sampledSeed ag geometry r (loss r) (price r)

/-- The only post-election change to the five entries is the
enlargement of the three Hessian bounds. -/
def samplingPlan (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) : SpatialGridPriceBook :=
  {samplingQuote ag geometry loss price with kernel := kernel}

/-- After the order election the multiplicities, Gaussian prices,
inverse costs and determinant allowances may all change. -/
theorem samplingPlan_parameters (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (r : ℕ) :
    samplingAt (q:=q) j dual basis ag geometry (samplingPlan ag geometry loss price kernel) r =
      earlySampling (q:=q) j dual basis ag geometry r (loss r) :=
  earlySampling_eq (q:=q) j dual basis ag geometry r (loss r) (price r)

theorem samplingPlan_window (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (r : ℕ) :
    let P := samplingAt (q:=q) j dual basis ag geometry (samplingPlan ag geometry loss price kernel) r
    P.β < P.η ∧ spatialPrimaryLoss n P.β P.β ≤ 1/40 ∧
      P.β+P.β ≤ 2*(P.β+P.η) ∧ P.detLoss < physicalFeedbackMargin r-P.β-P.β ∧
      ∀ i, 12*(n:ℝ)*(P.β+P.β+P.β) <
        min (P.η-P.β) (((loss r).exponent i:ℝ)*P.η-2*((loss r).dimension i:ℝ)*P.β) :=
  original_calibrated_spatial_moment_window (Key₁:=Key) (codim₁:=q) j dual basis ag geometry r
    (samplingGrade r) (fun i ↦ MaterialGridKernelCosts.rates basis ((price r).inverse i))
    (normalPurchase n r (loss r) (price r)) (price r).multiplicity (price r).nodes
    (loss r).dimension (loss r).exponent
    (price r).mass (price r).intensity (price r).shape (price r).frequency

/-- Exact, real-valued movement and comparison prices for
`spatialPrimaryCosts_of_counted_atoms_direct` on a later site.
The resulting equalities include the NNReal round trip. -/
theorem samplingPlan_primary (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (r : ℕ)
    (L : MixedPhysicalSite Key idx n M) (same : L.atlas = ag) (window : L.window = geometry.window) :
    let plan := samplingPlan ag geometry loss price kernel
    let p := price r
    let m := samplingGrade r
    let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
    let total := spatialPrimaryTotalPrice n (p.multiplicity*p.nodes) 1 2 (p.mass*p.intensity)
    (plan.primaryK r:ℝ) = total*(packetTransitionPrice (L.transition g) g *
      spatialPrimaryNativePrice g p.frequency p.shape) ∧
    (plan.primaryFee r:ℝ) = total*(gaussianProjectionFactor L.atlas L.window L.closed L.inside m *
      p.projection) := by
  intro plan p m g total
  have fees := quotedPrimary_nonneg ag geometry r (price r)
  have tr := mixedSite_transition_eq_early ag geometry L same window g
  have read : gaussianProjectionFactor L.atlas L.window L.closed L.inside m =
      gaussianProjectionFactor ag geometry.window geometry.closed geometry.inside m := by
    simp only [same,window]
  rw [tr,read]
  exact ⟨Real.coe_toNNReal _ fees.1,Real.coe_toNNReal _ fees.2⟩

/-- The original finite cardinality bound is enough to pay the
calibrated rate read by the actual mixed stages. -/
theorem samplingPlan_count {Cell : Type*}
    (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (r : ℕ) (cells : Finset Cell) :
    let plan := samplingPlan ag geometry loss price kernel
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 ≤ δ →
      (cells.card:ℝ) ≤ ((price r).multiplicity*(price r).nodes:ℕ)*(2*(2*h^(-(P.β+P.β)))+5)^n →
      (plan.seed r).primaryCount.Pays h δ (P.β+P.η) 0 (cells.card:ℝ) :=
  original_calibrated_spatial_count (Key₁:=Key) (codim₁:=q) j dual basis ag geometry r
    (samplingGrade r) (fun i ↦ MaterialGridKernelCosts.rates basis ((price r).inverse i))
    (normalPurchase n r (loss r) (price r)) (price r).multiplicity (price r).nodes
    (loss r).dimension (loss r).exponent
    (price r).mass (price r).intensity (price r).shape (price r).frequency cells

/-- The same amplitude satisfies the joint bad-event bounds for every
test and keeps both cutoff radii in both physical collars. -/
def samplingBounds (loss : SamplingLosses Test) (price : SamplingPrices Test)
    {r : ℕ} (P : PhysicalFeedbackParameters n r) (h : ℝ) : Prop :=
  h ≤ (price.allowance:ℝ) ∧ h < 1 ∧
  (∀ i, ((price.ordinary i:ℝ)*h^(P.η-P.β) +
      (price.angular i:ℝ)*h^((loss.exponent i:ℝ)*P.η-2*(loss.dimension i:ℝ)*P.β)) *
      (1+(price.dependence i:ℝ)*h^(-(12*(n:ℝ)*(P.β+P.β+P.β)))) ≤ 1/4) ∧
  h^P.β ≤ 1 ∧ ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β →
    2 * (Real.sqrt (h^x) / h^P.β) ≤ min ag.radius (collar.radius:ℝ) ∧
    0 < Real.sqrt (h^x)*h^P.β ∧ Real.sqrt (h^x)*h^P.β ≤ Real.sqrt (h^x)

theorem exists_sampling_entry (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (r : ℕ) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ (entry:ℝ) →
      samplingBounds ag geometry collar (loss r) (price r)
        (earlySampling (q:=q) j dual basis ag geometry r (loss r)) h := by
  let kernel := fun k ↦ (price k).kernel
  let P := samplingAt (q:=q) j dual basis ag geometry (samplingPlan ag geometry loss price kernel) r
  have window := samplingPlan_window (q:=q) j dual basis ag geometry loss price kernel r
  obtain ⟨test,ht,small,joint⟩ := exists_finite_sampling_power_cap P
    (fun i ↦ ((loss r).exponent i:ℝ)) (loss r).dimension window.2.2.2.2
    (price r).ordinary (price r).angular (price r).dependence
  let radius : Pos := ⟨min ag.radius (collar.radius:ℝ),lt_min ag.radius_pos collar.radius.2⟩
  obtain ⟨cut,hc,_,tube⟩ := exists_spatial_cutoff_cap P 2 radius
  refine ⟨⟨min ((price r).allowance:ℝ) (min test cut),
    lt_min (price r).allowance.2 (lt_min ht hc)⟩,?_⟩
  intro h hp eligible
  have both : h ≤ min test cut := eligible.trans (min_le_right _ _)
  have t := both.trans (min_le_left _ _)
  have support := tube h hp (both.trans (min_le_right _ _))
  rw [← samplingPlan_parameters (q:=q) j dual basis ag geometry loss price kernel r]
  refine ⟨eligible.trans (min_le_left _ _),t.trans_lt small,joint h hp t,support.1,?_⟩
  intro x hx
  simpa only [NNReal.coe_ofNat] using support.2 x hx

/-- No stage has been observed when the orders are chosen. Once the
finite numerical prices at those orders are supplied, a single complete
book pays the quoted prices at every amplitude up to its own cap. -/
theorem exists_spatial_purchase (loss : ℕ → SamplingLosses Test) :
    ∃ orders : ℕ → SamplingOrders, ∀ price : ℕ → SamplingPrices Test,
      ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
        (∀ r i, (kernel r i).angles = ((price r).kernel i).angles ∧
          (kernel r i).rowSlope = ((price r).kernel i).rowSlope ∧
          ((price r).kernel i).hessian ≤ (kernel r i).hessian) ∧
        ∀ r,
          let plan := samplingPlan ag geometry loss price kernel
          let P := samplingAt (q:=q) j dual basis ag geometry plan r
          (orders r).Covers (loss r) P ∧ 0 < fundedCap (q:=q) j dual basis ag geometry collar plan r ∧
          fundedCap (q:=q) j dual basis ag geometry collar plan r ≤
            fundedCap (q:=q) j dual basis ag geometry collar (samplingQuote ag geometry loss price) r ∧
          ∀ h : ℝ, 0 < h → h ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r →
            samplingBounds ag geometry collar (loss r) (price r) P h ∧
            ((fourthAt (q:=q) j dual basis ag geometry plan r).coefficient:ℝ)*h^(blockExponent r/64) ≤ min ((price r).target:ℝ) 1 ∧
            h ≤ (installedSpatialCollarLimit P (plan.seed r):ℝ) ∧
            h ≤ (fundedBandLimit r (plan.seed r).buffered (price r).target:ℝ) ∧
            (commonMaterialDeterminantPrice (plan.seed r).buffered.determinant:ℝ)*
              h^physicalFeedbackGain r ≤ ((price r).target:ℝ) := by
  choose orders high using fun r ↦ exists_sampling_orders (loss r)
    (earlySampling (q:=q) j dual basis ag geometry r (loss r))
  refine ⟨orders,?_⟩
  intro price
  choose entry paid using exists_sampling_entry (q:=q) j dual basis ag geometry collar loss price
  let base := samplingQuote ag geometry loss price
  obtain ⟨kernel,fees,limits⟩ := exists_funded_stage_limits (q:=q) j dual basis ag geometry collar
    base (fun r ↦ (price r).target) entry
  refine ⟨kernel,fees,?_⟩
  intro r plan P
  have same : P = earlySampling (q:=q) j dual basis ag geometry r (loss r) :=
    samplingPlan_parameters (q:=q) j dual basis ag geometry loss price kernel r
  refine ⟨by rw [same]; exact high r,
    fundedCap_pos (q:=q) j dual basis ag geometry collar plan r,(limits r).1,?_⟩
  intro h hp eligible
  have receipt := stageLimit_spec (q:=q) j dual basis ag geometry plan r (price r).target
    (entry r) hp (eligible.trans (limits r).2)
  refine ⟨?_,receipt.2⟩
  rw [same]
  exact paid r h hp receipt.1

#print axioms SamplingLosses
#print axioms SamplingOrders
#print axioms SamplingPrices
#print axioms SamplingOrders.Covers
#print axioms exists_sampling_orders
#print axioms samplingGrade
#print axioms firstMeanOrder
#print axioms SamplingLosses.seed
#print axioms normalPurchase
#print axioms normalPurchase_paid
#print axioms sampledSeed
#print axioms earlySampling
#print axioms earlySampling_eq
#print axioms quotedPrimary
#print axioms quotedPrimary_nonneg
#print axioms samplingQuote
#print axioms samplingPlan
#print axioms samplingPlan_parameters
#print axioms samplingPlan_window
#print axioms samplingPlan_primary
#print axioms samplingPlan_count
#print axioms samplingBounds
#print axioms exists_sampling_entry
#print axioms exists_spatial_purchase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
