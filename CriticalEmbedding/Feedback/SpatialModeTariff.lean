import CriticalEmbedding.Feedback.SpatialSamplingTariff
import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase

/-! Choose the three mode thresholds from the actual purchased seed.
The primary count and both mean prices stay fixed. Only the external
allowance is reduced, before choosing the Hessian bounds. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- Read the unrounded reserve of the original selector for each degree.
The growth allowed to a later cover is the actual loss of the primary
count multiplied by the elected beta plus eta. -/
theorem prepaid_mode_reserve (r m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let depth := nativeGridFeedbackDepth n r
    let P := nativeGridFeedbackParameters (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m R cost count
    let c := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m depth R cost count P i
    c.cutLoss + ((i.val+2:ℕ):ℝ)*((cost.primaryCount.loss:ℝ)*(P.β+P.η)) + c.seedLoss ≤ 1/160 := by
  intro depth P c
  let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis m depth R cost count
  let inventory := nativeGridParameterLoss (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
    j dual basis r m R cost count
  have fee := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ i)
  change (((i.val+2:ℕ):ℝ)*(cost.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*(P.β+P.η) ≤ 1/160 at fee
  rw [add_mul,mul_assoc] at fee
  change 0 + ((i.val+2:ℕ):ℝ)*((cost.primaryCount.loss:ℝ)*(P.β+P.η)) +
    ((book.1 i).loss:ℝ)*(P.β+P.η) ≤ 1/160
  rw [zero_add]
  exact fee

/-- The installed motion and comparison coefficients are retained in
the two mode prices. The mean estimates themselves are paid separately. -/
def PaidModes (r m : ℕ) (inverse : Fin 3 → MixedInverseRates)
    (seed : NativeGridSeedCosts) (limit : ℝ) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let R := fun i ↦ (MaterialGridKernelCosts.rates basis (inverse i)).buffered
  let cost := seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let count := nativeGridCountRate idx n
  let P := nativeGridFeedbackParameters (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m R cost count
  let rates := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m depth R cost count P
  ∀ L : MixedPhysicalSite Key idx n M, L.atlas = ag → L.window = geometry.window →
    L.amplitude ≤ limit → ∀ i : Fin 3, ∀ rate loss : ℝ≥0,
    rate ≤ seed.primaryCount.coefficient → (loss:ℝ) ≤ (seed.primaryCount.loss:ℝ)*(P.β+P.η) →
    let g := quarticFeedbackBase m depth i
    mixedModeFitsFour (q:=q) j dual basis L (R i) (rates i) g depth i rate loss ∧
    (mixedUnitFees (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis (R i) g depth).1 * (((rates i).determinant:ℝ)*L.amplitude^(rates i).gap) ≤ 1

theorem exists_paid_modes (r m : ℕ) (inverse : Fin 3 → MixedInverseRates)
    (seed : NativeGridSeedCosts) :
    ∃ limit : Pos, PaidModes (q:=q) j dual basis ag geometry r m inverse seed (limit:ℝ) := by
  let depth := nativeGridFeedbackDepth n r
  let R := fun i ↦ (MaterialGridKernelCosts.rates basis (inverse i)).buffered
  let cost := seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let count := nativeGridCountRate idx n
  let P := nativeGridFeedbackParameters (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m R cost count
  let rates := prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m depth R cost count P
  let growth : ℝ≥0 := ⟨(seed.primaryCount.loss:ℝ)*(P.β+P.η),
    mul_nonneg seed.primaryCount.loss.2 (add_nonneg P.beta_pos.le P.eta_pos.le)⟩
  choose entry pos _ pay using fun i : Fin 3 ↦
    exists_mixed_mode_entry (κ:=Key) (q:=q) j dual basis ag geometry (R i) (rates i)
      (quarticFeedbackBase m depth i) depth i seed.primaryCount.coefficient growth
      (physicalFeedbackGain_pos r) (prepaid_mode_reserve (q:=q) (idx:=idx) (M:=M)
        j dual basis r m R cost count i)
  let limit : Pos := ⟨min (entry 0) (min (entry 1) (entry 2)),lt_min (pos 0) (lt_min (pos 1) (pos 2))⟩
  have below (i : Fin 3) : (limit:ℝ) ≤ entry i := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨limit,?_⟩
  unfold PaidModes
  intro d raw prices cuts pars c L atlas window early i rate loss many low
  exact pay i L atlas window (early.trans (below i)) rate loss many low

theorem PaidModes.shrink {r m : ℕ} {inverse : Fin 3 → MixedInverseRates}
    {seed : NativeGridSeedCosts} {a b : ℝ} (paid : PaidModes (q:=q) j dual basis ag geometry r m inverse seed b)
    (le : a ≤ b) : PaidModes (q:=q) j dual basis ag geometry r m inverse seed a := by
  unfold PaidModes
  intro d raw prices cuts pars c L atlas window early
  exact paid L atlas window (early.trans le)

variable {Test : Type*} [Fintype Test]

def ModeEntry (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos)
    (r : ℕ) (plan : SpatialGridPriceBook) : Prop :=
  SamplingEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric r plan ∧
    PaidModes (q:=q) j dual basis ag geometry r (samplingGrade r) (plan.inverse r) (plan.seed r) (fundedCap (q:=q) j dual basis ag geometry collar plan r)

theorem modeEntry_local (orders : ℕ → SamplingOrders) (loss : ℕ → SamplingLosses Test)
    (price : ℕ → SamplingPrices Test) (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    LocalTariff (ModeEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric) := by
  intro r a b agree paid
  have localPrice := samplingEntry_local (q:=q) j dual basis ag geometry collar
    orders loss price minimum raw metric
  refine ⟨localPrice r a b agree paid.1,?_⟩
  rw [← AgreesAt.cap (q:=q) j dual basis ag geometry collar agree,
    ← agree.2.2.1,← agree.2.2.2.2]
  exact paid.2

/-- Reserve the mode ceiling before buying the Hessian prices.
Changing only the external allowance leaves all five entries of the
executed book unchanged, including every undiscounted mean charge. -/
def withModeLimit (p : SamplingPrices Test) (entry : Pos) : SamplingPrices Test :=
  {p with allowance := ⟨min (p.allowance:ℝ) (entry:ℝ),lt_min p.allowance.2 entry.2⟩}

theorem samplingPlan_withModeLimit (loss : ℕ → SamplingLosses Test) (price : ℕ → SamplingPrices Test)
    (entry : ℕ → Pos) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) :
    samplingPlan ag geometry loss (fun r ↦ withModeLimit (price r) (entry r)) kernel =
      samplingPlan ag geometry loss price kernel := rfl

theorem exists_prepaid_mode_prefix (loss : ℕ → SamplingLosses Test)
    (minimum : ℕ → ℝ) (raw : ℕ → Pos) (metric : Pos) :
    ∃ orders : ℕ → SamplingOrders, ∀ price : ℕ → SamplingPrices Test,
      let eligible := ModeEntry (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric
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
        ∀ r, eligible r (samplingPlan ag geometry loss (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel) := by
    let raised := fun i ↦ (price i).reserve n i (k i) (raw i) metric
    choose entry modes using fun r ↦ exists_paid_modes (q:=q) j dual basis ag geometry
      r (samplingGrade r) (raised r).inverse (sampledSeed ag geometry r (loss r) (raised r))
    let ticket := fun r ↦ withModeLimit (raised r) (entry r)
    obtain ⟨kernel,fees,paid⟩ := purchase ticket
    let plan := samplingPlan ag geometry loss raised kernel
    have same : samplingPlan ag geometry loss ticket kernel = plan := samplingPlan_withModeLimit ag geometry loss raised entry kernel
    refine ⟨kernel,?_⟩
    intro r
    have charges := paid r
    dsimp only at charges
    rw [same] at charges
    have ceiling := charges.2.2.2 (fundedCap (q:=q) j dual basis ag geometry collar plan r) charges.2.1 le_rfl
    have both : fundedCap (q:=q) j dual basis ag geometry collar plan r ≤ min ((raised r).allowance:ℝ) (entry r:ℝ) := ceiling.1.1
    refine ⟨?_,PaidModes.shrink (q:=q) j dual basis ag geometry (modes r)
      (both.trans (min_le_right _ _))⟩
    refine ⟨k r,large r,reserve_paid (loss r) (price r) n r (k r) (raw r) metric,
      rfl,rfl,rfl,rfl,fees r,charges.1,charges.2.1,?_⟩
    intro h hp small
    have actual := charges.2.2.2 h hp small
    exact ⟨⟨small.trans (both.trans (min_le_left _ _)),actual.1.2⟩,actual.2⟩
  refine ⟨supply,?_⟩
  intro bad every
  refine funded_first_blocked_prefix eligible
    (modeEntry_local (q:=q) j dual basis ag geometry collar orders loss price minimum raw metric) ?_ bad every
  choose k large using fun r ↦ exists_nat_ge (minimum r)
  obtain ⟨kernel,ok⟩ := supply k large
  exact fun r ↦ ⟨samplingPlan ag geometry loss (fun i ↦ (price i).reserve n i (k i) (raw i) metric) kernel,ok r⟩

#print axioms prepaid_mode_reserve
#print axioms PaidModes
#print axioms exists_paid_modes
#print axioms PaidModes.shrink
#print axioms ModeEntry
#print axioms modeEntry_local
#print axioms withModeLimit
#print axioms samplingPlan_withModeLimit
#print axioms exists_prepaid_mode_prefix

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
