import CriticalEmbedding.Feedback.MaterialHaarRoom
import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Feedback.ChargedAtlasComparison

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold IsManifold Metric MeasureTheory
open CriticalEmbedding.Phase1 Convergence Endpoint Installation SignedPencils.P04
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

/-- The projection price depends only on the two purchased row bounds,
the dimension and the derivative order. -/
def registeredActualProjectionPrice (n m : ℕ) (B I : ℝ) : ℝ :=
  (Endpoint.exists_physical_projection_positive_jet_price (n:=n) (q:=criticalDim n-n)
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n) B I m).choose

theorem registered_actual_projection_price_nonneg (n m : ℕ) (B I : ℝ) :
    0 ≤ registeredActualProjectionPrice n m B I :=
  (Endpoint.exists_physical_projection_positive_jet_price (n:=n) (q:=criticalDim n-n)
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n) B I m).choose_spec.1

variable {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

/-- Use the purchased spatial jets on the observation ball. In the
registered stress coordinates the metric is the Euclidean Riesz map,
so the purchased right inverse already has the required norm bound. -/
theorem registered_actual_projection_price (site : Site) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (m : ℕ) (le : m ≤ ord) (b : Pos) (fit : (b:ℝ) ≤ 2*t)
    (O : Set X) (op : IsOpen O) (inside : O ⊆ P.window) :
    ForcingJet m b O O (fun z => metricKernelProjection (N₁.metric z) (N₁.row z))
      (registeredActualProjectionPrice n m B I) := by
  have rows := (paid.2 b fit O inside).1
  have smooth : ContDiffOn ℝ ∞ N₁.row O :=
    N₁.rowSmooth.mono (fun _ hz => P.inDomain (inside hz))
  simp only [metricEq]
  exact (Endpoint.exists_physical_projection_positive_jet_price (n:=n) (q:=criticalDim n-n)
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n) B I m).choose_spec.2
      b O O N₁.row op Subset.rfl (fun z hz => (paid.1 z (inside hz)).1) smooth
      (fun k _ hk => rows.2 k (hk.trans le)) (fun z hz => (paid.1 z (inside hz)).2.2.1)

/-- The two harmonic widths share the owner, projection ball and price
table at every purchased grade. -/
abbrev RegisteredActualProjectionPrices (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {o : L}
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (J : ℕ) (B I : ℝ) (anchor : M) : Prop :=
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let O := ball (site.chart o anchor) (2*r)
    ∀ m ≤ J, ∀ b : Pos, (b:ℝ) ≤ 2*(mesh:ℝ) →
      ForcingJet m b O O (fun z => metricKernelProjection (N₁.metric z) (N₁.row z))
        (registeredActualProjectionPrice n m B I)

#print axioms registered_actual_projection_price_nonneg
#print axioms registered_actual_projection_price

#print axioms RegisteredActualProjectionPrices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
