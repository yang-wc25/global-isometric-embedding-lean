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


## SC1 selected contract (phase one; no proof body)

Claim 7460941309. Earlier pointwise-buffer proposals and a separate reference-threshold proposal are superseded. All fixed atlas, buffer and low-class inputs below precede the threshold; the actual W and D follow it. Exact selected text SHA-256: 07be8ccbb013a285345711cec3720e8e20cf4c8fc19aca6acef1b4f72ab14df4 (3223 UTF-8 bytes).

~~~lean
import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain

noncomputable section
open Set Bundle Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] [Finite κ]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_later_threshold_for_smoothed_comparison_first_array
    (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (d : κ → OpenPartialHomeomorph M X) (hd : ∀ p, d p ∈ maximalAtlas IM ∞ M)
    (K : κ → Set X) (hK : ∀ p, IsCompact (K p)) (hKd : ∀ p, K p ⊆ (d p).target)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ ε : ℝ) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (M₀ J L : ℕ) (P T B : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (part : SmoothPartitionOfUnity ι IM M univ)
    (e : ι → OpenPartialHomeomorph M X) (he : ∀ i, e i ∈ maximalAtlas IM ∞ M)
    (hpart : part.IsSubordinate (fun i ↦ (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hsupp : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hone : ∀ i, EqOn (θ i) (fun _ ↦ 1) (V i))
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hbuf : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ i, ∀ w ∈ U i,
      ∀ a ∈ tsupport (smoothingKernel n M₀), w - b • a ∈ V i)
    (hcard : ∀ p, ∀ z ∈ K p, (part.fintsupport ((d p).symm z)).card ≤ L)
    (hmem : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      e i ((d p).symm z) ∈ U i)
    (hpartJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z), ∀ a ≤ J + 1,
      ‖iteratedFDeriv ℝ a ((part i) ∘ (d p).symm) z‖ ≤ P)
    (htransJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      ∀ a, 1 ≤ a → a ≤ J + 1 → ‖iteratedFDeriv ℝ a ((e i) ∘ (d p).symm) z‖ ≤ T ^ a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ t → ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ a ≤ 3, ∀ w ∈ V i, ‖iteratedFDeriv ℝ a (W ∘ (e i).symm) w‖ ≤ B) →
        ∀ D : SymmetricTensorSection (I := IM) (M := M),
          let b := u * h ^ ε
          let pair := smoothedCorrectionPair M₀ b part e θ W D
          let Fbar : M → Y := fun x ↦ F x + ((s : ℝ) * μ) • pair.1 x
          ∀ (p : κ) (c y : X), c + (s : ℝ) • y ∈ K p → ∀ j : ℕ, 2 ≤ j → j ≤ J →
            b ^ (j - 1) * ‖iteratedFDeriv ℝ j
              (fderiv ℝ (nativePosition (Fbar ∘ ((d p).symm : X → M)) c s)) y‖ ≤ 1
~~~

## SC1 anonymous same-h quota consumer (phase one; no proof body)

This will belong to SmoothedComparisonFirstArrayChecks.lean. It preserves the exact pair, position and h of SC1. Exact selected text SHA-256: 1579190918fc72924992ee342ab95f96c3d83b6d89122a4682421d0487caaabc (3418 UTF-8 bytes).

~~~lean
import CriticalEmbedding.Convergence.BlockSchedule
import CriticalEmbedding.Convergence.PrefixBudget
import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain

noncomputable section
open Set Bundle Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] [Finite κ]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example
    (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (d : κ → OpenPartialHomeomorph M X) (hd : ∀ p, d p ∈ maximalAtlas IM ∞ M)
    (K : κ → Set X) (hK : ∀ p, IsCompact (K p)) (hKd : ∀ p, K p ⊆ (d p).target)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ ε : ℝ) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (M₀ J L : ℕ) (P T B : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (part : SmoothPartitionOfUnity ι IM M univ)
    (e : ι → OpenPartialHomeomorph M X) (he : ∀ i, e i ∈ maximalAtlas IM ∞ M)
    (hpart : part.IsSubordinate (fun i ↦ (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hsupp : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hone : ∀ i, EqOn (θ i) (fun _ ↦ 1) (V i))
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hbuf : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ i, ∀ w ∈ U i,
      ∀ a ∈ tsupport (smoothingKernel n M₀), w - b • a ∈ V i)
    (hcard : ∀ p, ∀ z ∈ K p, (part.fintsupport ((d p).symm z)).card ≤ L)
    (hmem : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      e i ((d p).symm z) ∈ U i)
    (hpartJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z), ∀ a ≤ J + 1,
      ‖iteratedFDeriv ℝ a ((part i) ∘ (d p).symm) z‖ ≤ P)
    (htransJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      ∀ a, 1 ≤ a → a ≤ J + 1 → ‖iteratedFDeriv ℝ a ((e i) ∘ (d p).symm) z‖ ≤ T ^ a)
    (r : ℕ) (Cₐ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ t →
      Cₐ * h ^ (1 / 3 : ℝ) / (1 - h ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ movementQuota ρ r ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ a ≤ 3, ∀ w ∈ V i, ‖iteratedFDeriv ℝ a (W ∘ (e i).symm) w‖ ≤ B) →
        ∀ D : SymmetricTensorSection (I := IM) (M := M),
          let b := u * h ^ ε
          let pair := smoothedCorrectionPair M₀ b part e θ W D
          let Fbar : M → Y := fun x ↦ F x + ((s : ℝ) * μ) • pair.1 x
          ∀ (p : κ) (c y : X), c + (s : ℝ) • y ∈ K p → ∀ j : ℕ, 2 ≤ j → j ≤ J →
            b ^ (j - 1) * ‖iteratedFDeriv ℝ j
              (fderiv ℝ (nativePosition (Fbar ∘ ((d p).symm : X → M)) c s)) y‖ ≤ 1
~~~
