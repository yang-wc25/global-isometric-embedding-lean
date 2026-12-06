# Exact local contracts: V1 and V2

These are proof-free declaration texts, not accepted Lean theorems. Namespace declarations are deliberately not compiled from this Markdown. No placeholder axiom or sorry is introduced.

## V1

```lean
import CriticalEmbedding.Correction.Phase1.NativeFiniteReturnBounds
import CriticalEmbedding.Convergence.ScaleDecay

open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Convergence Correction.Phase1

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem nativePlacementJet_le_of_velocityTable
    (r k : ℕ) (hk : k ≤ Checks.observedGrade (blockExponent r))
    {h β C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hβ0 : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hC : 0 ≤ C)
    {O : Set X} (hO : IsOpen O) {z : X} (hz : z ∈ O) (V : X → Y)
    (hvalue : ‖V z‖ ≤ C * h ^ (2 / 5 : ℝ))
    (hvelocity : NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
      O z (h ^ (blockExponent r + 2 * β)) V (C * h ^ (2 / 5 : ℝ))) :
    ‖iteratedFDeriv ℝ k V z‖ ≤ C * h ^ (1 / 3 : ℝ)
```

## V2

```lean
import CriticalEmbedding.ThirdBatch09.NativeVelocityJets
import CriticalEmbedding.Endpoint.ChartBuffer
import GlobalEmbedding.Offline.FiniteBlockSchedule

open Set Manifold IsManifold GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09

open Convergence Correction.Phase1

variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]

local notation "IM" => 𝓘(ℝ, X)

theorem scheduled_chartJets_of_nativeVelocityTables
    (x : M) (material : OpenPartialHomeomorph M X)
    (hmaterial : material ∈ maximalAtlas IM ∞ M) (hx : x ∈ material.source)
    (U : ℕ → M → Y) (native : ℕ → X → Y) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (c : X) {P O : Set X} (hP : IsOpen P) (hPx : material x ∈ P) (hO : IsOpen O)
    (hscale : MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c)) P O)
    (hnative : ∀ j, ContDiffOn ℝ ∞ (native j) O)
    (hid : ∀ j, EqOn (U j ∘ material.symm)
      (fun z ↦ ((s : ℝ) * μ) • native j ((s : ℝ)⁻¹ • (z - c))) P)
    (entry : ℕ → ℕ) (hz : entry 0 = 0) (he : StrictMono entry)
    (h C β : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hβ0 : ∀ r, 0 ≤ β r)
    (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (hvalue : ∀ j, ∀ z ∈ O,
      ‖native j z‖ ≤ C (stageIndex entry j) * h j ^ (2 / 5 : ℝ))
    (hvelocity : ∀ j, ∀ z ∈ O,
      let r := stageIndex entry j
      NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
        O z (h j ^ (blockExponent r + 2 * β r)) (native j) (C r * h j ^ (2 / 5 : ℝ))) :
    ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      ∀ k : ℕ, ∃ A : ℝ, ∀ r, k ≤ Checks.observedGrade (blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ W,
          ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W y‖ ≤
            A * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))
```

## Consumer contract

An anonymous consumer will instantiate V2 separately at each point with the exact U j = move (stageIndex entry j) (state j) (state (j+1)) used by Endpoint.scheduled_embedding_of_chart_residuals_and_budgets. It will replace only that theorem's hgraded input, deriving it from V2. The given original g, fixed target E (criticalDim n), actual update relation, all original amplitude/quotas, same-move height budgets, and FixedChartResidualBounds will remain unchanged. The consumer must return that theorem's literal F0 + tsum U conclusion. It does not prove the upstream physical representation or Q04.
