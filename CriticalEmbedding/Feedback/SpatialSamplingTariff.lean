import CriticalEmbedding.Feedback.SpatialSamplingPurchase

/-! A local tariff with cofinal mean and original-metric reserves.
The cofinal index is chosen before the Hessian allowance. The physical
test can still depend on the whole executed book. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
variable {Test : Type*} [Fintype Test] {n q : ℕ}

/-- Simultaneously pay the Gram bill at the fourth receiving grade,
the raw chart fee for each coordinate slot and the metric conversion.
The amount is computed from the increased first-mean coefficient. -/
def SamplingPrices.reserve (price : SamplingPrices Test) (n r k : ℕ) (raw metric : Pos) :
    SamplingPrices Test :=
  let source := max price.source (k:ℝ≥0)
  let coeff := max 0 (max source (max price.position price.velocity))
  let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 2
  let gram := (2:ℝ)^g*(coeff:ℝ)*(coeff:ℝ)
  let bill := (k:ℝ)*max (((n:ℝ)+1)^2) ((metric:ℝ)^2)*(raw:ℝ)
  {price with
    source := source
    second := max price.second (k:ℝ≥0)
    movement := fun i ↦ max (price.movement i) (k:ℝ≥0)
    comparison := fun i ↦ max (max (price.comparison i) (k:ℝ≥0))
      (max gram.toNNReal bill.toNNReal)}

/-- The first four inequalities use the same cost as the two division
tests. In particular the fourth reserve is for the actual first mean. -/
def MeanReserve (n r k : ℕ) (raw metric : Pos) (cost : NativeGridSeedCosts) : Prop :=
  let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 2
  (2:ℝ)^g*((cost.mean 0).coefficient:ℝ)*((cost.mean 0).coefficient:ℝ) ≤ (cost.meanError 2:ℝ) ∧
  (∀ i, (k:ℝ≥0) ≤ cost.meanMovement i ∧ (k:ℝ≥0) ≤ cost.meanError i) ∧
  ((firstMeanOrder n r+3:ℕ):ℝ≥0)*(cost.mean 0).coefficient ≤ cost.meanMovement 0 ∧
  (∀ i, (k:ℝ≥0) ≤ (cost.mean i).coefficient) ∧
  1 ≤ (cost.meanError 0:ℝ) ∧
  (k:ℝ) ≤ (cost.meanError 0:ℝ)/(raw:ℝ)/(((n:ℝ)+1)^2) ∧
  (k:ℝ) ≤ (cost.meanError 0:ℝ)/(raw:ℝ)/((metric:ℝ)^2)

theorem reserve_paid (loss : SamplingLosses Test) (price : SamplingPrices Test)
    (n r k : ℕ) (raw metric : Pos) :
    MeanReserve n r k raw metric (normalPurchase n r loss (price.reserve n r k raw metric)) := by
  let p := price.reserve n r k raw metric
  let cost := normalPurchase n r loss p
  let coeff := (cost.mean 0).coefficient
  let g := quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 2
  let gram := (2:ℝ)^g*(coeff:ℝ)*(coeff:ℝ)
  let slot := ((n:ℝ)+1)^2
  let bill := (k:ℝ)*max slot ((metric:ℝ)^2)*(raw:ℝ)
  have paid := normalPurchase_paid n r loss p
  have movement (i : Fin 3) : p.movement i ≤ cost.meanMovement i := paid.2.2.2.2.2.2.2.1 i
  have compare (i : Fin 3) : p.comparison i ≤ cost.meanError i := paid.2.2.2.2.2.2.2.2.1 i
  have extra (i : Fin 3) : max gram.toNNReal bill.toNNReal ≤ cost.meanError i :=
    (le_max_right _ _).trans (compare i)
  have gPaid : gram.toNNReal ≤ cost.meanError 2 := (le_max_left _ _).trans (extra 2)
  have bPaid : bill.toNNReal ≤ cost.meanError 0 := (le_max_right _ _).trans (extra 0)
  have account : bill ≤ (cost.meanError 0:ℝ) := (Real.le_coe_toNNReal _).trans bPaid
  have unit : (3:ℝ≥0) ≤ cost.meanError 0 := le_max_left _ _
  have three : (3:ℝ) ≤ (cost.meanError 0:ℝ) := by exact_mod_cast unit
  have bound (x : ℝ) (hx : 0 < x) (limit : x ≤ max slot ((metric:ℝ)^2)) :
      (k:ℝ) ≤ (cost.meanError 0:ℝ)/(raw:ℝ)/x := by
    rw [le_div_iff₀ hx,le_div_iff₀ raw.2]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg k)) raw.2.le).trans account
  refine ⟨(Real.le_coe_toNNReal gram).trans gPaid,?_,paid.2.2.2.2.2.1,?_,
    (by norm_num : (1:ℝ) ≤ 3).trans three,
    bound slot (by unfold slot; positivity) (le_max_left _ _),
    bound _ (sq_pos_of_pos metric.2) (le_max_right _ _)⟩
  · intro i
    have low : (k:ℝ≥0) ≤ p.comparison i := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨(le_max_right _ _).trans (movement i),low.trans (compare i)⟩
  · intro i
    fin_cases i
    · exact (le_max_right _ _).trans paid.2.2.1
    · exact le_max_right _ _

variable {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

section Agreement
variable {a b : SpatialGridPriceBook} {r : ℕ}

theorem AgreesAt.parameters (agree : a.AgreesAt b r) :
    samplingAt (q:=q) j dual basis ag geometry a r =
      samplingAt (q:=q) j dual basis ag geometry b r := by
  unfold samplingAt
  rw [agree.2.2.1,agree.2.2.2.2]

theorem AgreesAt.fraction (agree : a.AgreesAt b r) :
    fundedFraction j dual basis ag geometry collar a r =
      fundedFraction j dual basis ag geometry collar b r := by
  -- Project away the dependent positivity proofs before changing the row.
  let value (kernel : Fin 3 → MaterialGridKernelCosts) (inverse : Fin 3 → MixedInverseRates)
      (seed : NativeGridSeedCosts) : ℝ :=
    let common := commonMaterialSpectralFraction
      (fun i ↦ (kernel i).spectralFraction j dual basis (inverse i))
    let radius := min (min 1 (common:ℝ)) ((collar.radius:ℝ)/2)
    let price := commonMaterialDeterminantPrice seed.determinant
    min 1 (min (ag.radius/(2*(Real.sqrt (n:ℝ)+1))) (radius/((Real.sqrt (n:ℝ)+1)*(price:ℝ))))
  apply Subtype.ext
  change value (a.kernel r) (a.inverse r) (a.seed r) =
    value (b.kernel r) (b.inverse r) (b.seed r)
  rw [agree.2.2.2.1,agree.2.2.1,agree.2.2.2.2]

theorem AgreesAt.cap (agree : a.AgreesAt b r) :
    fundedCap (q:=q) j dual basis ag geometry collar a r =
      fundedCap (q:=q) j dual basis ag geometry collar b r := by
  unfold fundedCap
  rw [agree.2.2.1,agree.2.2.2.2,AgreesAt.fraction j dual basis ag geometry collar agree]

theorem AgreesAt.gram (agree : a.AgreesAt b r) :
    fourthAt (q:=q) j dual basis ag geometry a r =
      fourthAt (q:=q) j dual basis ag geometry b r := by
  unfold fourthAt
  rw [agree.2.2.1,agree.2.2.2.2]

theorem AgreesAt.returns (agree : a.AgreesAt b r) :
    spatialFeedbackPrices (q:=q) j dual basis ag geometry r (samplingGrade r) (a.inverse r) (a.seed r) =
      spatialFeedbackPrices (q:=q) j dual basis ag geometry r (samplingGrade r) (b.inverse r) (b.seed r) := by
  rw [agree.2.2.1,agree.2.2.2.2]

end Agreement

/-- At a given stage the numerical prices, the index and the degree
are bound to the same five entries of the executing book. -/
def SamplingEntry (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (r : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  ∃ k : ℕ, minimum r ≤ (k:ℝ) ∧ MeanReserve n r k (raw r) metric (plan.seed r) ∧
      let p := (price r).reserve n r k (raw r) metric
      let P := samplingAt (q:=q) j dual basis ag geometry plan r
      plan.primaryK r = (quotedPrimary ag geometry r p).1.toNNReal ∧
      plan.primaryFee r = (quotedPrimary ag geometry r p).2.toNNReal ∧
      plan.seed r = sampledSeed ag geometry r (loss r) p ∧ plan.inverse r = p.inverse ∧
      (∀ i, (plan.kernel r i).angles = (p.kernel i).angles ∧
        (plan.kernel r i).rowSlope = (p.kernel i).rowSlope ∧
        (p.kernel i).hessian ≤ (plan.kernel r i).hessian) ∧
      (orders r).Covers (loss r) P ∧ 0 < fundedCap (q:=q) j dual basis ag geometry collar plan r ∧
      ∀ h : ℝ, 0 < h → h ≤ fundedCap (q:=q) j dual basis ag geometry collar plan r →
        samplingBounds ag geometry collar (loss r) p P h ∧
        ((fourthAt (q:=q) j dual basis ag geometry plan r).coefficient:ℝ)*h^(blockExponent r/64) ≤ min (p.target:ℝ) 1 ∧
        h ≤ (installedSpatialCollarLimit P (plan.seed r):ℝ) ∧
        h ≤ (fundedBandLimit r (plan.seed r).buffered p.target:ℝ) ∧
        (commonMaterialDeterminantPrice (plan.seed r).buffered.determinant:ℝ)*
          h^physicalFeedbackGain r ≤ (p.target:ℝ)

theorem samplingEntry_local (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    LocalTariff (SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric) := by
  intro r a b agree
  unfold SamplingEntry
  rw [AgreesAt.parameters (q:=q) j dual basis ag geometry agree,
    AgreesAt.cap (q:=q) j dual basis ag geometry collar agree,
    AgreesAt.gram (q:=q) j dual basis ag geometry agree,
    agree.1,agree.2.1,agree.2.2.1,agree.2.2.2.1,agree.2.2.2.2]
  exact fun receipt ↦ receipt

/-- Simultaneous supply, for any complete choice of cofinal indices
and finite fees. On every execution on which some stage fails, one
first obstruction now works for all admissible quotes at that stage. -/
theorem exists_prepaid_sampling_prefix (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders, ∀ price : ℕ → SamplingPrices Test,
      let eligible := SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric
      (∀ (k : ℕ → ℕ), (∀ r, minimum r ≤ (k r:ℝ)) →
        ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
          ∀ r, eligible r (samplingPlan ag geometry loss
            (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel)) ∧
      ∀ bad : SpatialGridPriceBook → ℕ → Prop,
        (∀ plan, (∀ i, eligible i plan) → ∃ i, bad plan i) →
        FirstBlockedPrefix eligible bad := by
  obtain ⟨orders,purchase⟩ := exists_spatial_purchase (q:=q) j dual basis ag geometry collar loss
  refine ⟨orders,?_⟩
  intro price eligible
  have supply (k : ℕ → ℕ) (large : ∀ r, minimum r ≤ (k r:ℝ)) :
      ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
        ∀ r, eligible r (samplingPlan ag geometry loss
          (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel) := by
    let raised := fun i ↦ (price i).reserve n i (k i) (raw i) metric
    obtain ⟨kernel,fees,paid⟩ := purchase raised
    refine ⟨kernel,?_⟩
    intro r
    exact ⟨k r,large r,reserve_paid (loss r) (price r) n r (k r) (raw r) metric,
      rfl,rfl,rfl,rfl,fees r,(paid r).1,(paid r).2.1,(paid r).2.2.2⟩
  refine ⟨supply,?_⟩
  intro bad every
  refine funded_first_blocked_prefix eligible
    (samplingEntry_local (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric) ?_ bad every
  choose k large using fun r ↦ exists_nat_ge (minimum r)
  obtain ⟨kernel,ok⟩ := supply k large
  exact fun r ↦ ⟨samplingPlan ag geometry loss
    (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel,ok r⟩

#print axioms SamplingPrices.reserve
#print axioms MeanReserve
#print axioms reserve_paid
#print axioms AgreesAt.parameters
#print axioms AgreesAt.fraction
#print axioms AgreesAt.cap
#print axioms AgreesAt.gram
#print axioms AgreesAt.returns
#print axioms SamplingEntry
#print axioms samplingEntry_local
#print axioms exists_prepaid_sampling_prefix

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
