import CriticalEmbedding.Feedback.SpatialMenuPurchase
import CriticalEmbedding.Feedback.SpatialMeanFloor
import CriticalEmbedding.Feedback.SpatialFamilyPayment

/-! Allocate the finite sums at the same grade and the same inverse as
the actual book. Each menu entry can be charged for its own fully
reserved means and independently for each family of oscillations. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Test : Type*} [Fintype Test]

/-- Reserve the Gram and slot prices before adding each mode budget.
The two external allowances and the selected inverse are unchanged. -/
def SamplingPrices.forFamilies (request : SamplingPrices Test)
    (n r k : ℕ) (loss : SamplingLosses Test) (raw metric : Pos) (families : Fin 3 → ℕ) :
    SamplingPrices Test :=
  let p := request.reserve n r k raw metric
  let cost := normalPurchase n r loss p
  {p with movement := fun i ↦ cost.meanMovement i + families i
          comparison := fun i ↦ cost.meanError i + families i}

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (win : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag win.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos}
  {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- The menu member's internal reserve index is independent of any
extra reserve used at the final purchase. Both use the same sampling
parameters. Only the inverse actually chosen by the plan is used. -/
theorem SamplingEntry.family_prices
    (entry : SamplingEntry (q:=q) j dual basis ag win collar orders loss price minimum raw metric r plan)
    (request : SamplingPrices Test) (k : ℕ) (families : Fin 3 → ℕ)
    (covered : (request.forFamilies n r k (loss r) (raw r) metric families).CoveredBy (price r)) :
    let p := request.reserve n r k (raw r) metric
    let cost := sampledSeed ag win r (loss r) p
    let R := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let table := spatialFeedbackPrices (q:=q) j dual basis ag win r (samplingGrade r)
      (plan.inverse r) (plan.seed r)
    MeanReserve n r k (raw r) metric cost ∧
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag win r (samplingGrade r) R cost =
      samplingAt (q:=q) j dual basis ag win plan r ∧
    ∀ i : Fin 3, (cost.meanMovement i:ℝ)+(families i:ℝ) ≤ ((table i).1.toNNReal:ℝ) ∧
      (cost.meanError i:ℝ)+(families i:ℝ) ≤ ((table i).2.toNNReal:ℝ) := by
  intro p cost R table
  have charged := SamplingEntry.pays_covered (q:=q) j dual basis ag win collar entry covered
  refine ⟨reserve_paid (loss r) request n r k (raw r) metric,?_,?_⟩
  · obtain ⟨h,_,_,_,_,seed,inverse,_⟩ := entry
    have same : samplingAt (q:=q) j dual basis ag win plan r =
        earlySampling (q:=q) j dual basis ag win r (loss r) := by
      unfold samplingAt
      rw [seed,inverse]
      exact earlySampling_eq (q:=q) j dual basis ag win r (loss r)
        ((price r).reserve n r h (raw r) metric)
    exact (earlySampling_eq (q:=q) j dual basis ag win r (loss r)
      {p with inverse := plan.inverse r}).trans same.symm
  · intro i
    have bound := charged.2.2.2.2.2.2.2.2.1 i
    have left : cost.meanMovement i + families i ≤ (plan.seed r).meanMovement i := bound.1
    have right : cost.meanError i + families i ≤ (plan.seed r).meanError i := bound.2.1
    have paid := spatialFeedbackPrices_pays_means (q:=q) j dual basis ag win r (samplingGrade r)
      (plan.inverse r) (plan.seed r) i
    constructor
    · exact le_trans (by exact_mod_cast left) paid.1
    · exact le_trans (by exact_mod_cast right) paid.2

#print axioms SamplingPrices.forFamilies
#print axioms SamplingEntry.family_prices

/-- Pay the response for the very spectrum used to read the mean.
The label map can be chosen after the site, within the number of
families allowed by the quote. The selected field is fixed. -/
theorem SamplingEntry.family_solution
    (site : MixedPhysicalSite Key idx n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3} {Cut A : Type*} [Fintype Cut]
    [Fintype A] [DecidableEq A]
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (request : SamplingPrices Test) (k : ℕ) (families : Fin 3 → ℕ)
    (covered : (request.forFamilies n r k (loss r) (raw r) metric families).CoveredBy (price r))
    (many : Fintype.card A ≤ families i) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let p := request.reserve n r k (raw r) metric
    let cost := sampledSeed site.atlas geometry r (loss r) p
    let R := fun l ↦ MaterialGridKernelCosts.rates basis (plan.inverse r l)
    let m := samplingGrade r
    let L := site.withMaterialPhases phase wave
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
    let amount := spatialFeedbackPrices (q:=q) j dual basis site.atlas geometry r m
      (plan.inverse r) (plan.seed r) i
    SamplingEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum raw metric r plan →
    ∀ (mean : MaterialGridMeanData (q:=q) j dual basis site phase wave r m R cost U V Z i)
      (data : QuarticComponentData n idx G.count) (modes : Fin G.count → QuarticModeField n M)
      (tag : Fin G.count → A),
    (∀ a, G.reads data a) → data.meanValue = mean.value → data.meanError = mean.error →
    (∀ a, data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a)) →
    (∀ t, quarticModeBill L i.succ grade data (fun a ↦ tag a = t)) →
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      (amount.1.toNNReal:ℝ) (amount.2.toNNReal:ℝ)
      {QuarticWeight.fromComponents data.wavelength (finiteNormalMean Finset.univ mean.summands) modes} := by
  intro geometry p cost R m L grade amount entry mean data modes tag read value error ready paid
  have prices := SamplingEntry.family_prices (q:=q) j dual basis site.atlas geometry rim
    entry request k families covered
  have bought := prices.2.2 i
  have card : (Fintype.card A:ℝ) ≤ (families i:ℝ) := by exact_mod_cast many
  have solved := RegisteredGridSpectrum.solve_paid_families (q:=q) site phase wave G j dual basis
    r m R cost mean data modes tag read value error ready paid
  exact quarticComponentSolve_retain_field solved le_rfl L.positive.le
    (Real.rpow_nonneg L.positive.le _)
    ((add_le_add le_rfl card).trans bought.1) ((add_le_add le_rfl card).trans bought.2) rfl

#print axioms SamplingEntry.family_solution

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
