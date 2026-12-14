import CriticalEmbedding.Feedback.SpatialSamplingTariff

/-! Charge a finite menu of alternatives at one sampling loss and
one order. A tag can select any member after the installation. All
estimates use the executed seed and the same physical amplitude. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

variable {Test Tag : Type*}

/-- Numerical comparison at fixed orders and losses. The determinant
coefficient is an upper bound, while the squared Gram reserve, the
allowable entry amplitude and the target tolerance are lower bounds. -/
structure SamplingPrices.CoveredBy (request common : SamplingPrices Test) : Prop where
  inverse : ∀ i, (request.inverse i).PaidBy (common.inverse i)
  angles : ∀ i, (request.kernel i).angles ≤ (common.kernel i).angles
  slope : ∀ i, (request.kernel i).rowSlope ≤ (common.kernel i).rowSlope
  hessian : ∀ i, (request.kernel i).hessian ≤ (common.kernel i).hessian
  determinant : ∀ i, (request.determinant i:ℝ) ≤ (common.determinant i:ℝ)
  source : request.source ≤ common.source
  position : request.position ≤ common.position
  velocity : request.velocity ≤ common.velocity
  second : request.second ≤ common.second
  movement : ∀ i, request.movement i ≤ common.movement i
  comparison : ∀ i, request.comparison i ≤ common.comparison i
  multiplicity : request.multiplicity ≤ common.multiplicity
  nodes : request.nodes ≤ common.nodes
  mass : request.mass ≤ common.mass
  intensity : request.intensity ≤ common.intensity
  shape : request.shape ≤ common.shape
  frequency : request.frequency ≤ common.frequency
  projection : request.projection ≤ common.projection
  ordinary : ∀ i, request.ordinary i ≤ common.ordinary i
  angular : ∀ i, request.angular i ≤ common.angular i
  dependence : ∀ i, request.dependence i ≤ common.dependence i
  target : (common.target:ℝ) ≤ (request.target:ℝ)
  allowance : (common.allowance:ℝ) ≤ (request.allowance:ℝ)

private theorem menu_positive_bounds [Fintype Tag] (p : Tag → Pos) :
    ∃ upper lower : Pos, ∀ t, (p t:ℝ) ≤ (upper:ℝ) ∧ (lower:ℝ) ≤ (p t:ℝ) := by
  let high := 1 + ∑ t, (p t:ℝ)
  let den := 1 + ∑ t, (p t:ℝ)⁻¹
  have hp : 0 < high := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun t _ ↦ (p t).2.le)
  have hd : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun t _ ↦ (inv_pos.mpr (p t).2).le)
  refine ⟨⟨high,hp⟩,⟨1/den,one_div_pos.mpr hd⟩,?_⟩
  intro t
  have inv : (p t:ℝ)⁻¹ ≤ den := (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a ↦ (p a:ℝ)⁻¹) (fun a _ ↦ (inv_pos.mpr (p a).2).le)
      (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨(Finset.single_le_sum (s:=Finset.univ) (f:=fun a ↦ (p a:ℝ))
    (fun a _ ↦ (p a).2.le) (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one),?_⟩
  change 1/den ≤ (p t:ℝ)
  apply (div_le_iff₀ hd).mpr
  simpa only [mul_inv_cancel₀ (p t).2.ne'] using mul_le_mul_of_nonneg_left inv (p t).2.le

/-- The seven fields used by the primary count and the two primary
prices are the literal finite sums. No positive lower bound is imposed
on the mass or the projection of a zero request. -/
structure MenuTotals [Fintype Tag] (menu : Tag → SamplingPrices Test)
    (common : SamplingPrices Test) : Prop where
  multiplicity : common.multiplicity = ∑ t, (menu t).multiplicity
  nodes : common.nodes = ∑ t, (menu t).nodes
  mass : common.mass = ∑ t, (menu t).mass
  intensity : common.intensity = ∑ t, (menu t).intensity
  shape : common.shape = ∑ t, (menu t).shape
  frequency : common.frequency = ∑ t, (menu t).frequency
  projection : common.projection = ∑ t, (menu t).projection

/-- Only the fixed menu enters the sums. There is no choice of
observation point, installed map, reference map or last budget. -/
theorem exists_exact_sampling_price [Fintype Tag] (menu : Tag → SamplingPrices Test) :
    ∃ common : SamplingPrices Test, MenuTotals menu common ∧
      ∀ t, (menu t).CoveredBy common := by
  let total := fun f : Tag → ℝ≥0 ↦ ∑ t, f t
  let size := fun f : Tag → ℕ ↦ ∑ t, f t
  have pay (f : Tag → ℝ≥0) (t : Tag) : f t ≤ total f :=
    Finset.single_le_sum (f:=f) (fun _ _ ↦ bot_le) (Finset.mem_univ t)
  have enough (f : Tag → ℕ) (t : Tag) : f t ≤ size f :=
    Finset.single_le_sum (f:=f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  choose inverse paid using fun i : Fin 3 ↦
    exists_prepaid_material_inverseRates (fun t ↦ (menu t).inverse i)
  choose determinant _ covers using fun i : Fin 3 ↦
    menu_positive_bounds (fun t ↦ (menu t).determinant i)
  obtain ⟨_,target,accuracy⟩ := menu_positive_bounds (fun t ↦ (menu t).target)
  obtain ⟨_,allowance,small⟩ := menu_positive_bounds (fun t ↦ (menu t).allowance)
  let common : SamplingPrices Test :=
    { inverse := inverse
      kernel := fun i ↦
        ⟨total (fun t ↦ ((menu t).kernel i).angles),
          total (fun t ↦ ((menu t).kernel i).rowSlope),
          total (fun t ↦ ((menu t).kernel i).hessian)⟩
      determinant := determinant
      source := total (fun t ↦ (menu t).source)
      position := total (fun t ↦ (menu t).position)
      velocity := total (fun t ↦ (menu t).velocity)
      second := total (fun t ↦ (menu t).second)
      movement := fun i ↦ total (fun t ↦ (menu t).movement i)
      comparison := fun i ↦ total (fun t ↦ (menu t).comparison i)
      multiplicity := size (fun t ↦ (menu t).multiplicity)
      nodes := size (fun t ↦ (menu t).nodes)
      mass := total (fun t ↦ (menu t).mass)
      intensity := total (fun t ↦ (menu t).intensity)
      shape := total (fun t ↦ (menu t).shape)
      frequency := total (fun t ↦ (menu t).frequency)
      projection := total (fun t ↦ (menu t).projection)
      ordinary := fun i ↦ total (fun t ↦ (menu t).ordinary i)
      angular := fun i ↦ total (fun t ↦ (menu t).angular i)
      dependence := fun i ↦ total (fun t ↦ (menu t).dependence i)
      target := target
      allowance := allowance }
  refine ⟨common,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro t
  exact ⟨fun i ↦ paid i t,
    fun i ↦ pay (fun a ↦ ((menu a).kernel i).angles) t,
    fun i ↦ pay (fun a ↦ ((menu a).kernel i).rowSlope) t,
    fun i ↦ pay (fun a ↦ ((menu a).kernel i).hessian) t,
    fun i ↦ (covers i t).1,
    pay (fun a ↦ (menu a).source) t, pay (fun a ↦ (menu a).position) t,
    pay (fun a ↦ (menu a).velocity) t, pay (fun a ↦ (menu a).second) t,
    fun i ↦ pay (fun a ↦ (menu a).movement i) t, fun i ↦ pay (fun a ↦ (menu a).comparison i) t,
    enough (fun a ↦ (menu a).multiplicity) t, enough (fun a ↦ (menu a).nodes) t,
    pay (fun a ↦ (menu a).mass) t, pay (fun a ↦ (menu a).intensity) t,
    pay (fun a ↦ (menu a).shape) t, pay (fun a ↦ (menu a).frequency) t,
    pay (fun a ↦ (menu a).projection) t, fun i ↦ pay (fun a ↦ (menu a).ordinary i) t,
    fun i ↦ pay (fun a ↦ (menu a).angular i) t, fun i ↦ pay (fun a ↦ (menu a).dependence i) t,
    (accuracy t).2,(small t).2⟩

theorem exists_common_sampling_price [Fintype Tag] (menu : Tag → SamplingPrices Test) :
    ∃ common : SamplingPrices Test, ∀ t, (menu t).CoveredBy common := by
  obtain ⟨p,_,payments⟩ := exists_exact_sampling_price menu
  exact ⟨p,payments⟩

variable {request common : SamplingPrices Test} {n q : ℕ}

/-- The extra reserve for the original metric can only increase the
relevant prices. In particular neither the calibration nor the two
tolerances change when the cofinal index is supplied. -/
theorem SamplingPrices.CoveredBy.reserve
    (covered : request.CoveredBy common) (n r k : ℕ) (raw metric : Pos) :
    request.CoveredBy (common.reserve n r k raw metric) where
  inverse := covered.inverse
  angles := covered.angles
  slope := covered.slope
  hessian := covered.hessian
  determinant := covered.determinant
  source := covered.source.trans (le_max_left _ _)
  position := covered.position
  velocity := covered.velocity
  second := covered.second.trans (le_max_left _ _)
  movement := fun i ↦ (covered.movement i).trans (le_max_left _ _)
  comparison := fun i ↦ (covered.comparison i).trans ((le_max_left _ _).trans (le_max_left _ _))
  multiplicity := covered.multiplicity
  nodes := covered.nodes
  mass := covered.mass
  intensity := covered.intensity
  shape := covered.shape
  frequency := covered.frequency
  projection := covered.projection
  ordinary := covered.ordinary
  angular := covered.angular
  dependence := covered.dependence
  target := covered.target
  allowance := covered.allowance

theorem SamplingPrices.CoveredBy.mean (covered : request.CoveredBy common)
    (n r : ℕ) (loss : SamplingLosses Test) :
    let K := normalPurchase n r loss common
    request.source ≤ (K.mean 0).coefficient ∧ request.position ≤ (K.mean 0).coefficient ∧
    request.velocity ≤ (K.mean 0).coefficient ∧ request.second ≤ (K.mean 1).coefficient ∧
    ∀ i, request.movement i ≤ K.meanMovement i ∧ request.comparison i ≤ K.meanError i ∧
      (request.determinant i:ℝ) ≤ (K.determinant i:ℝ) := by
  intro K
  let base := loss.seed common.determinant common.second common.movement common.comparison
  let initial := originalFirstMeanSeedCosts base (firstMeanOrder n r)
    common.source common.position common.velocity
  have first := originalFirstMeanSeedCosts_paid base (firstMeanOrder n r)
    common.source common.position common.velocity
  refine ⟨covered.source.trans first.1,covered.position.trans first.2.1,
    covered.velocity.trans first.2.2.1,covered.second,?_⟩
  intro i
  refine ⟨?_,(covered.comparison i).trans (le_max_right _ _),covered.determinant i⟩
  have prior : request.movement i ≤ initial.meanMovement i :=
    (covered.movement i).trans (first.2.2.2.2.2.1 i)
  by_cases last : i = 2
  · subst i
    exact prior.trans (le_max_left _ _)
  · change request.movement i ≤ (if i = 2 then max (initial.meanMovement 2)
      (((firstMeanOrder n r+3:ℕ):ℝ≥0)*(initial.mean 0).coefficient) else initial.meanMovement i)
    rw [if_neg last]
    exact prior

variable {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- The actual operator uses a recomputed kernel price, then doubles
both jet constants. Compare these installed inverse rates as well. -/
theorem covered_material_rates {a b : MixedInverseRates} (pay : a.PaidBy b) :
    (MaterialGridKernelCosts.rates basis a).buffered.PaidBy
      (MaterialGridKernelCosts.rates basis b).buffered := by
  have low : (MaterialGridKernelCosts.joint b:ℝ) ≤ (MaterialGridKernelCosts.joint a:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le_max le_rfl (show (a.rightInverse:ℝ) ≤ b.rightInverse from pay.inverse))
  have columns : kernelColumnPrice basis (MaterialGridKernelCosts.joint a) ≤
      kernelColumnPrice basis (MaterialGridKernelCosts.joint b) := by
    change 2*(∑ x, ‖basis x‖)/(MaterialGridKernelCosts.joint a:ℝ) ≤
      2*(∑ x, ‖basis x‖)/(MaterialGridKernelCosts.joint b:ℝ)
    exact div_le_div_of_nonneg_left (by positivity) (MaterialGridKernelCosts.joint b).2 low
  exact ⟨pay.phase,mul_le_mul_of_nonneg_left pay.phaseJet (by positivity),
    mul_le_mul_of_nonneg_left pay.shapeJet (by positivity),columns,pay.inverse,pay.frame,
    pay.strength,pay.immersion,pay.position⟩

/-- On the same physical windows, increasing the tag and node
inventories pays the actual position and projection prices. -/
theorem quotedPrimary_mono (covered : request.CoveredBy common) (r : ℕ) :
    (quotedPrimary ag geometry r request).1 ≤ (quotedPrimary ag geometry r common).1 ∧
    (quotedPrimary ag geometry r request).2 ≤ (quotedPrimary ag geometry r common).2 := by
  let m := samplingGrade r
  let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
  let total := fun p : SamplingPrices Test ↦ spatialPrimaryTotalPrice n
    (p.multiplicity*p.nodes) 1 2 (p.mass*p.intensity)
  let tr := packetTransitionPrice (ag.integerPacketTransitionCost geometry.window
    geometry.closed geometry.inside g) g
  let proj := gaussianProjectionFactor ag geometry.window geometry.closed geometry.inside m
  have trPos : 0 ≤ tr := by
    have price : 0 ≤ ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside g :=
      zero_le_one.trans (ag.integerPacketTransitionCost_spec geometry.window geometry.closed geometry.inside g).1
    unfold tr packetTransitionPrice
    positivity
  have projPos : 0 ≤ proj :=
    (gaussianProjectionFactor_spec ag geometry.window geometry.closed geometry.inside m).2.1
  have totalPos : 0 ≤ total common := by unfold total spatialPrimaryTotalPrice; positivity
  have tags : request.multiplicity*request.nodes ≤ common.multiplicity*common.nodes :=
    Nat.mul_le_mul covered.multiplicity covered.nodes
  have radii : request.mass*request.intensity ≤ common.mass*common.intensity :=
    mul_le_mul covered.mass covered.intensity bot_le bot_le
  have enlarged : total request ≤ total common := by
    unfold total spatialPrimaryTotalPrice
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr tags) (by positivity)) (Real.sqrt_nonneg _))
      radii (by positivity) (by positivity)
  have native : spatialPrimaryNativePrice g request.frequency request.shape ≤
      spatialPrimaryNativePrice g common.frequency common.shape := by
    unfold spatialPrimaryNativePrice
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
          (max_le_max le_rfl (show (request.frequency:ℝ) ≤ common.frequency from covered.frequency)) _)
        (by positivity)) (show (request.shape:ℝ) ≤ common.shape from covered.shape)
        request.shape.2 (by positivity)) (by norm_num)
  have low : 0 ≤ spatialPrimaryNativePrice g request.frequency request.shape := by
    unfold spatialPrimaryNativePrice
    positivity
  exact ⟨mul_le_mul enlarged (mul_le_mul_of_nonneg_left native trPos) (mul_nonneg trPos low) totalPos,
    mul_le_mul enlarged (mul_le_mul_of_nonneg_left
      (show (request.projection:ℝ) ≤ common.projection from covered.projection) projPos)
      (mul_nonneg projPos request.projection.2) totalPos⟩

theorem samplingBounds_of_covered (covered : request.CoveredBy common)
    (loss : SamplingLosses Test) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (positive : 0 < h)
    (paid : samplingBounds ag geometry collar loss common P h) :
    samplingBounds ag geometry collar loss request P h := by
  refine ⟨paid.1.trans covered.allowance,paid.2.1,?_,paid.2.2.2⟩
  intro i
  have increase (a b : ℝ≥0) (le : a ≤ b) (x : ℝ) : (a:ℝ)*h^x ≤ (b:ℝ)*h^x :=
    mul_le_mul_of_nonneg_right le (Real.rpow_nonneg positive.le _)
  refine le_trans ?_ (paid.2.2.1 i)
  exact mul_le_mul (add_le_add (increase _ _ (covered.ordinary i) _)
    (increase _ _ (covered.angular i) _))
    (add_le_add le_rfl (increase _ _ (covered.dependence i) _)) (by positivity) (by positivity)

variable [Fintype Test]

/-- Compare a row of the installed price book directly with one of
the preassigned numerical requests. The Gram tensor and all powers
on the right hand side are those of the executed row. -/
def ChargedSamplingPrice (orders : SamplingOrders) (loss : SamplingLosses Test)
    (r : ℕ) (plan : SpatialGridPriceBook) (price : SamplingPrices Test) : Prop :=
  let K := plan.seed r
  let P := samplingAt (q:=q) j dual basis ag geometry plan r
  let cap := fundedCap (q:=q) j dual basis ag geometry collar plan r
  let primary := quotedPrimary ag geometry r price
  orders.Covers loss P ∧ 0 < cap ∧
    primary.1 ≤ (plan.primaryK r:ℝ) ∧ primary.2 ≤ (plan.primaryFee r:ℝ) ∧
    price.source ≤ (K.mean 0).coefficient ∧ price.position ≤ (K.mean 0).coefficient ∧
    price.velocity ≤ (K.mean 0).coefficient ∧ price.second ≤ (K.mean 1).coefficient ∧
    (∀ i, price.movement i ≤ K.meanMovement i ∧ price.comparison i ≤ K.meanError i ∧
      (price.determinant i:ℝ) ≤ (K.determinant i:ℝ)) ∧
    (∀ i, (price.inverse i).PaidBy (plan.inverse r i) ∧
      (MaterialGridKernelCosts.rates basis (price.inverse i)).buffered.PaidBy
        (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered ∧
      (price.kernel i).angles ≤ (plan.kernel r i).angles ∧
      (price.kernel i).rowSlope ≤ (plan.kernel r i).rowSlope ∧
      (price.kernel i).hessian ≤ (plan.kernel r i).hessian) ∧
    (∀ h : ℝ, 0 < h → h ≤ cap →
      samplingBounds ag geometry collar loss price P h ∧
      ((fourthAt (q:=q) j dual basis ag geometry plan r).coefficient:ℝ)*h^(blockExponent r/64) ≤
        min (price.target:ℝ) 1 ∧
      (commonMaterialDeterminantPrice K.buffered.determinant:ℝ)*
        h^physicalFeedbackGain r ≤ (price.target:ℝ))

theorem SamplingEntry.pays_covered
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos} {metric : Pos}
    {r : ℕ} {plan : SpatialGridPriceBook}
    (entry : SamplingEntry (q:=q) j dual basis ag geometry collar
      orders loss price minimum raw metric r plan)
    (covered : request.CoveredBy (price r)) :
    ChargedSamplingPrice (q:=q) j dual basis ag geometry collar (orders r) (loss r) r plan request := by
  obtain ⟨k,_,_,moving,charge,seed,inverse,kernel,high,pos,paid⟩ := entry
  have now := covered.reserve n r k (raw r) metric
  have primary := quotedPrimary_mono ag geometry now r
  obtain ⟨src,loc,vel,secondMean,other⟩ := now.mean n r (loss r)
  unfold ChargedSamplingPrice
  intro K P cap actual
  have written : K = sampledSeed ag geometry r (loss r) ((price r).reserve n r k (raw r) metric) := seed
  refine ⟨high,pos,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [moving]
    exact primary.1.trans (Real.le_coe_toNNReal _)
  · rw [charge]
    exact primary.2.trans (Real.le_coe_toNNReal _)
  · rw [written]
    exact src
  · rw [written]
    exact loc
  · rw [written]
    exact vel
  · rw [written]
    exact secondMean
  · rw [written]
    exact other
  · intro i
    obtain ⟨angles,slope,upper⟩ := kernel i
    rw [inverse,angles,slope]
    exact ⟨now.inverse i,covered_material_rates basis (now.inverse i),
      now.angles i,now.slope i,(now.hessian i).trans upper⟩
  · intro h hp within
    obtain ⟨events,gram,_,_,bands⟩ := paid h hp within
    exact ⟨samplingBounds_of_covered ag geometry collar now (loss r) P hp events,
      gram.trans (min_le_min now.target le_rfl),bands.trans now.target⟩

/-- The common quote pays every alternative for every legal execution.
No witness of the obstruction is chosen in this construction. -/
theorem exists_charged_sampling_menu [Fintype Tag]
    (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (r : ℕ) (menu : Tag → SamplingPrices Test) :
    ∃ common : SamplingPrices Test, (∀ t, (menu t).CoveredBy common) ∧
      ∀ plan, SamplingEntry (q:=q) j dual basis ag geometry collar
        orders loss (fun _ ↦ common) minimum raw metric r plan →
      ∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
        (orders r) (loss r) r plan (menu t) := by
  obtain ⟨common,paid⟩ := exists_common_sampling_price menu
  exact ⟨common,paid,fun _ entry t ↦ SamplingEntry.pays_covered
    (q:=q) j dual basis ag geometry collar entry (paid t)⟩

/-- Read a menu row on the actual installed chart family. The
reference field, centers and scale of the site are arbitrary, and
the coefficient of the fourth Gram term is the one for this book. -/
theorem ChargedSamplingPrice.on_site {orders : SamplingOrders} {loss : SamplingLosses Test}
    {r : ℕ} {plan : SpatialGridPriceBook} {price : SamplingPrices Test}
    (paid : ChargedSamplingPrice (q:=q) j dual basis ag geometry collar orders loss r plan price)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (atlas : site.atlas = ag) (window : site.window = geometry.window)
    (small : site.amplitude ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r) :
    let m := samplingGrade r
    let g := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
    let total := spatialPrimaryTotalPrice n (price.multiplicity*price.nodes) 1 2
      (price.mass*price.intensity)
    total*(packetTransitionPrice (site.transition g) g *
      spatialPrimaryNativePrice g price.frequency price.shape) ≤ (plan.primaryK r:ℝ) ∧
    total*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m *
      price.projection) ≤ (plan.primaryFee r:ℝ) ∧
    samplingBounds ag geometry collar loss price
      (samplingAt (q:=q) j dual basis ag geometry plan r) site.amplitude ∧
    ((fourthAt (q:=q) j dual basis ag geometry plan r).coefficient:ℝ)*
      site.amplitude^(blockExponent r/64) ≤ min (price.target:ℝ) 1 ∧
    (commonMaterialDeterminantPrice (plan.seed r).buffered.determinant:ℝ)*
      site.amplitude^physicalFeedbackGain r ≤ (price.target:ℝ) := by
  intro m g total
  obtain ⟨_,_,motion,bill,_,_,_,_,_,_,limits⟩ := paid
  have transition := mixedSite_transition_eq_early ag geometry site atlas window g
  have project : gaussianProjectionFactor site.atlas site.window site.closed site.inside m =
      gaussianProjectionFactor ag geometry.window geometry.closed geometry.inside m := by
    simp only [atlas,window]
  rw [transition,project]
  exact ⟨motion,bill,limits site.amplitude site.positive small⟩

#print axioms ChargedSamplingPrice.on_site
#print axioms SamplingPrices.CoveredBy
#print axioms MenuTotals
#print axioms exists_exact_sampling_price
#print axioms exists_common_sampling_price
#print axioms SamplingPrices.CoveredBy.reserve
#print axioms SamplingPrices.CoveredBy.mean
#print axioms covered_material_rates
#print axioms quotedPrimary_mono
#print axioms samplingBounds_of_covered
#print axioms ChargedSamplingPrice
#print axioms SamplingEntry.pays_covered
#print axioms exists_charged_sampling_menu

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
