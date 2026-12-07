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

## LG1 frozen public contract

Public context plus header: 3304 bytes; SHA-256 fd644225784e48890fa180e41776eb5e4a0a01a040a2aead03e56ea68d7ba1ad. This is proof-free phase-one text; no elaboration claim.

~~~lean
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.ChartBounds
import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Installation.PolarGap

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_uniform_smoothed_comparison_first_jet_guard
    (L : ℕ) (P T B₀ a₀ B₂ δ₀ : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha₀ : 0 < a₀)
    (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ a₀ / 12) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ c y : X,
      let q := nativeChart d c s
      let active := part.fintsupport (q.symm y)
      y ∈ q.target → active.card ≤ L →
        (∀ i ∈ active, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j ((part i) ∘ q.symm) y‖ ≤ P) →
        (∀ i ∈ active, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ((e i) ∘ q.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let A := fderiv ℝ f y
      A ∈ firstJets B₀ a₀ → ‖iteratedFDeriv ℝ 2 f y‖ ≤ B₂ →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let Abar := fderiv ℝ fbar y
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        ‖iteratedFDeriv ℝ j fbar y - iteratedFDeriv ℝ j f y‖ ≤ μ * δ₀) ∧
        ‖Abar - A‖ ≤ μ * δ₀ ∧
        Abar ∈ firstJets (B₀ + δ₀) (a₀ - δ₀) ∧
        ‖iteratedFDeriv ℝ 2 fbar y‖ ≤ B₂ + δ₀ ∧
        ‖(firstJetNormal Abar).starProjection - (firstJetNormal A).starProjection‖ ≤ (μ * δ₀) * (3 / a₀)
~~~

## LG1 anonymous actual third-jet and polar consumer

Context plus header: 3192 bytes; SHA-256 0cefa815d95dfd8a7ae6c0032dd72275e97771d8d6c09fb757e9c221914b2edb. The same single radius precedes all future data.

~~~lean
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.ChartBounds
import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Installation.PolarGap

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example
    (L : ℕ) (P T B₀ a₀ B₂ δ₀ : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha₀ : 0 < a₀)
    (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ a₀ / 12) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ c y : X,
      let q := nativeChart d c s
      let active := part.fintsupport (q.symm y)
      y ∈ q.target → active.card ≤ L →
        (∀ i ∈ active, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j ((part i) ∘ q.symm) y‖ ≤ P) →
        (∀ i ∈ active, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ((e i) ∘ q.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let A := fderiv ℝ f y
      A ∈ firstJets B₀ a₀ → ‖iteratedFDeriv ℝ 2 f y‖ ≤ B₂ →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let Abar := fderiv ℝ fbar y
      ∀ B₃ : ℝ, ‖iteratedFDeriv ℝ 3 f y‖ ≤ B₃ →
        ‖iteratedFDeriv ℝ 3 fbar y‖ ≤ B₃ + μ * δ₀ ∧
        ‖GlobalEmbedding.NormalPolar.actualPolarOperator
            (firstJetNormal Abar).starProjection (firstJetNormal A).starProjection -
          (firstJetNormal A).starProjection‖ ≤ (μ * δ₀) * (7 / a₀)
~~~

## SF1 frozen public contract

3335 UTF-8 bytes; SHA-256 6828c55a487a6d0daf82b0c8838ae6cf0603cfdd47681cdcccd0fa0dd3c392db, Git a0c691e0e024579fe0ed7c769b401d9b454eff53. Proof-free, not yet elaborated.

~~~lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonLowGuard
import CriticalEmbedding.Installation.ShapeOperator
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_uniform_smoothed_comparison_shape_floor
    (q L : ℕ) (P T B a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j, 1 ≤ j → j ≤ 3 →
          ‖iteratedFDeriv ℝ j ((e i) ∘ ob.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ i, ∀ y ∈ O, DifferentiableAt ℝ (ν i) y ∧ ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew : Fin q → X → Y := fun i ↦ ShapeResponse.transportedColumn f u μ (ν i)
      ∀ y ∈ O, ∀ v : E q, (α/2) * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ fbar νnew y v‖
~~~

## SF1 anonymous actual coefficient consumer

4006 UTF-8 bytes; SHA-256 89bb224b1c50715f45dcaf377f6f915cd58b4deb582e8b1eaf23967d792099a2, Git 6a03cd6258637456113c4fbd47de41866ec18e32. The same elected radius and actual maps/columns are retained.

~~~lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonLowGuard
import CriticalEmbedding.Installation.ShapeOperator
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example
    (q L : ℕ) (P T B a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j, 1 ≤ j → j ≤ 3 →
          ‖iteratedFDeriv ℝ j ((e i) ∘ ob.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y,
        (∀ i, ∀ y ∈ O, DifferentiableAt ℝ (ν i) y ∧ ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew : Fin q → X → Y := fun i ↦ ShapeResponse.transportedColumn f u μ (ν i)
      ∀ (forcing : X → X →L[ℝ] X →L[ℝ] ℝ) (J : ℕ) (σ : {r : ℝ // 0 < r})
        (Tf : ℝ) (Ri : Fin q → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (NewBatch09.normalizedNormalShapeRow μ fbar (νnew i)) O) →
        ContDiffOn ℝ ∞ forcing O →
        (∀ i, WeightedJetBound J σ O (NewBatch09.normalizedNormalShapeRow μ fbar (νnew i)) (Ri i)) →
        WeightedJetBound J σ O forcing Tf →
        ContDiffOn ℝ ∞ (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing) O ∧
        WeightedJetBound J σ O (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing)
          (NewBatch09.halfCoefficientJetBudget J (α / 2)
            (Real.sqrt (n : ℝ) * ∑ i, Ri i) (Real.sqrt (n : ℝ) * Tf))
~~~


## SF1.C2 — frozen anonymous consumer from actual smooth old columns

Issue 7462428583. Complete no-body context and head: 3804 UTF-8 bytes; SHA256 `06761e92ea799ecafb7f7955569460c6e546202763fbd1741b1c9bf4e586b88b`; Git blob `c59f2f64eea1b98b69901ae0cbf5b56e62bc0010`. The previous nine source headers are unchanged. The only upstream change from SF1.C is actual old-column C∞ regularity on the common open set, supplied after the columns are chosen; the same new-row regularity premise is derived internally. The literal high-order row/forcing prices and coefficient conclusion remain explicit. The header below is a specification and is intentionally not a compilable proof body.

```lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonShapeFloor
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example
    (q L : ℕ) (P T B a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ : ℕ) (s : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (b τ : ℝ), 0 < b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ (F W : M → Y), ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ j ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ j (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ j, 1 ≤ j → j ≤ 3 →
          ‖iteratedFDeriv ℝ j ((e i) ∘ ob.symm) y‖ ≤ T^j) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      ∀ ν : Fin q → X → Y, (∀ i, ContDiffOn ℝ ∞ (ν i) O) →
        (∀ i, ∀ y ∈ O, ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew : Fin q → X → Y := fun i ↦ ShapeResponse.transportedColumn f u μ (ν i)
      ∀ (forcing : X → X →L[ℝ] X →L[ℝ] ℝ) (J : ℕ) (σ : {r : ℝ // 0 < r})
        (Tf : ℝ) (Ri : Fin q → ℝ),
        ContDiffOn ℝ ∞ forcing O →
        (∀ i, WeightedJetBound J σ O (NewBatch09.normalizedNormalShapeRow μ fbar (νnew i)) (Ri i)) →
        WeightedJetBound J σ O forcing Tf →
        ContDiffOn ℝ ∞ (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing) O ∧
        WeightedJetBound J σ O (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing)
          (NewBatch09.halfCoefficientJetBudget J (α / 2)
            (Real.sqrt (n : ℝ) * ∑ i, Ri i) (Real.sqrt (n : ℝ) * Tf))
```

## 2026-12-06 WPR1 phase-one refinement (claim 7462721854)

Producer path: `CriticalEmbedding/ThirdBatch09/WeightedPolarResponse.lean`.

Frozen full head: 1052 UTF-8 bytes; SHA256 `9c11e84eb5ede5c290b64c69b534b5cebedb1f7029b440d53c3e069cb424c5ed`; Git blob `1e6161192b860ef1bf4e8a02d5d6757566b15c22`. The file below deliberately ends at the proposition and has no proof body.

```lean
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.NormalResponse
import Initialization.Geometry.CenteredRescaling

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => X →L[ℝ] Y

theorem exists_weighted_frameResponse_jets (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (A H : X → Frame),
        ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖A x v‖) →
        (∀ x ∈ O, ‖H x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O A M → WeightedJetBound (J + 1) σ O H M →
        JetBudget J σ O O (NormalResponse.frameResponse A H μ) K
```

Anonymous actual-column recipient path: `CriticalEmbedding/ThirdBatch09/WeightedPolarResponseChecks.lean`.

Frozen full head: 1188 UTF-8 bytes; SHA256 `be5dc05cdba1f8e04c33b7a938ac1a9e560073843ee0b61ba8122b8679a9fce2`; Git blob `9f85257a49d4f2c190c431f6233601875d4a587a`. There is one anonymous example, no new public constant.

```lean
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.Installation.NormalColumns

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

example (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (f u : X → Y),
        ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) →
        (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O (fderiv ℝ f) M →
        WeightedJetBound (J + 1) σ O (fderiv ℝ u) M →
        ∀ (ν : X → Y) (Vprice : ℝ),
          (∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x)) →
          JetBudget J σ O O ν Vprice →
          JetBudget J σ O O (NormalColumns.actualColumnResponse f u μ ν) (2 ^ J * K * Vprice)
```

Both dimensions, J, a and M precede K. Neither σ≤1 nor nonemptiness of O nor positivity of J/n/N is silently added. The derivative table includes grade zero. The actual receiver uses the original f+μu polar transport and the same old normal column; its final budget is exactly `2 ^ J * K * Vprice`. The full weighted row/forcing budgets of SF1 and C2 remain external. Canonical/source gates must eventually print the complete public @type and actual axioms; no gate for WPR1 has yet run.

## 2026-12-06 WSR1 phase-one refinement (claim 7462944129)

Producer path: `CriticalEmbedding/ThirdBatch09/TransportedShapeRowJets.lean`.
Complete no-body file: 1355 UTF-8 bytes; SHA256 `d437ea99134c280e695e2240a5b530bf5ee434f3dec4c61371be86c1b86f82bf`; Git blob `af849ff5f140a2cd5f973cbb6f854a30b9c179c8`.

```lean
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.ShapeResponse
import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import NormalPolar.ConstructionCompression

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

theorem normalizedNormalShapeRow_transport_jetBudget
    (J : ℕ) (σ : {r : ℝ // 0 < r}) (O : Set X) (hO : IsOpen O)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (f u ν : X → Y)
    (hf : ContDiffOn ℝ 2 f O) (hu : ContDiffOn ℝ 2 u O)
    (hn : ∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x))
    (V Q Rold Hf Hu : ℝ)
    (hν : JetBudget J σ O O ν V)
    (hQ : JetBudget J σ O O (NormalColumns.actualColumnResponse f u μ ν) Q)
    (hold : JetBudget J σ O O (NewBatch09.normalizedNormalShapeRow μ f ν) Rold)
    (hHf : JetBudget J σ O O (ShapeResponse.rawHessian f) Hf)
    (hHu : JetBudget J σ O O (ShapeResponse.rawHessian u) Hu) :
    JetBudget J σ O O
      (NewBatch09.normalizedNormalShapeRow μ (f + μ • u) (ShapeResponse.transportedColumn f u μ ν))
      (Rold + 2 ^ J * Q * Hf + 2 ^ J * (V + Q) * Hu)
```

Actual B09 coefficient recipient path: `CriticalEmbedding/ThirdBatch09/TransportedShapeRowJetsChecks.lean`.
Complete final no-body file: 2518 UTF-8 bytes; SHA256 `f71834488cd9a06664f0c6f2bb0e2bd339f5adc3b84c96eb6666af2cff1adab8`; Git blob `3cb73374c24356c848fb7b8780bed8d84c8635ea`.

```lean
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.ThirdBatch09.TransportedShapeRowJets
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients

noncomputable section
open Set
open scoped ContDiff BigOperators
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

example (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (f u : X → Y),
        ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) →
        (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O (fderiv ℝ f) M →
        WeightedJetBound (J + 1) σ O (fderiv ℝ u) M →
        ∀ (Hf Hu : ℝ), JetBudget J σ O O (ShapeResponse.rawHessian f) Hf →
          JetBudget J σ O O (ShapeResponse.rawHessian u) Hu →
        ∀ (q : ℕ) (ν : Fin q → X → Y) (V Rold : Fin q → ℝ),
          (∀ i, ∀ x ∈ O, ν i x ∈ firstJetNormal (fderiv ℝ f x)) →
          (∀ i, JetBudget J σ O O (ν i) (V i)) →
          (∀ i, JetBudget J σ O O (NewBatch09.normalizedNormalShapeRow μ f (ν i)) (Rold i)) →
          let Fnext := f + μ • u
          let Nnext := fun i : Fin q => ShapeResponse.transportedColumn f u μ (ν i)
          let Q := fun i : Fin q => 2 ^ J * K * V i
          let Ri := fun i : Fin q => Rold i + 2 ^ J * Q i * Hf + 2 ^ J * (V i + Q i) * Hu
          ∀ (forcing : X → X →L[ℝ] X →L[ℝ] ℝ) (α Tf : ℝ), 0 < α →
            (∀ i, ContDiffOn ℝ ∞ (NewBatch09.normalizedNormalShapeRow μ Fnext (Nnext i)) O) →
            ContDiffOn ℝ ∞ forcing O →
            (∀ x ∈ O, ∀ v : EuclideanSpace ℝ (Fin q),
              α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ Fnext Nnext x v‖) →
            WeightedJetBound J σ O forcing Tf →
            ContDiffOn ℝ ∞ (NewBatch09.inImageNormalCoefficient μ Fnext Nnext forcing) O ∧
              WeightedJetBound J σ O (NewBatch09.inImageNormalCoefficient μ Fnext Nnext forcing)
                (NewBatch09.halfCoefficientJetBudget J α (Real.sqrt (n : ℝ) * ∑ i, Ri i)
                  (Real.sqrt (n : ℝ) * Tf))
```

The producer retains only C² of f/u in addition to the actual displayed J-jet budgets. It does not require a new normality conclusion as input; the original polar compression formula supplies it. It does not require a width upper bound or exclude grade zero/empty O/zero dimensions.

The recipient fixes n,N,J,a,M before choosing K, then quantifies every physical scale/field and q. Its `Fnext`, `Nnext`, `Q` and `Ri` are literal local definitions for the same data. It accepts no new-row price premise. It retains the actual infinity regularity, positive α floor and forcing price needed by the existing B09 theorem and returns that same coefficient's smoothness and original halfCoefficientJetBudget, including both sqrt(n) factors. The previous 1697-byte hR-only working draft was not claimed or published and is superseded by this 2518-byte actual coefficient receiver.

## 2026-12-06 HG1 phase-one refinement (claim 7463250213)

Producer `CriticalEmbedding/ThirdBatch09/SmoothedComparisonHessianJets.lean`: 2865 UTF-8 bytes, SHA256 `48b38d418f17b098c83cb5f7b5b7d745203dbd595f60a45c6e1562ef4e657dbc`, Git `cf9e9d5e4b8350d34e69f653c78fe1bd05b566fc`. Complete head, no body:

```lean
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.ShapeResponse

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_smoothed_comparison_hessian_jetBudget
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        (σ : ℝ) ≤ b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      JetBudget J σ O O (ShapeResponse.rawHessian u) (K * B)
```

Actual WPR receiver `CriticalEmbedding/ThirdBatch09/SmoothedComparisonHessianJetsChecks.lean`: 2953 UTF-8 bytes, SHA256 `a1a0c7b077960bed70e1dcb102ef24531c470c51e3fe4d6dadb2ff14a98edcc7`, Git `4135db8eef9e78ba336046b2206e1a447c28ac1f`. One anonymous example, no public name:

```lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ KH : ℝ, 0 < KH ∧ ∀ (B Mdf a : ℝ), 0 ≤ B → 0 ≤ Mdf → 0 < a →
      ∃ KP : ℝ, 0 < KP ∧
      ∀ (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → μ ≤ 1 → 0 < b → b ≤ 1 →
        (σ : ℝ) ≤ b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) →
        WeightedJetBound (J + 1) σ O (fderiv ℝ f) Mdf →
        (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a / 12) →
        JetBudget J σ O O (ShapeResponse.rawHessian u) (KH * B) ∧
          JetBudget J σ O O (NormalResponse.actualNormalResponse f u μ) KP
```

HG1 does not assume F smooth, D smooth, μ≤1, s≤1, 0 in the observation target, an external Hessian price or a high derivative table of u. The consumer explicitly adds the original smooth F and μ≤1 needed for its actual WPR use. It retains the genuine old df budget/lower reserve and the low du bound. Its actual normal response uses the same f+μu=fbar. J=0, B=0, empty O and zero dimensions remain included. No proof or native result is part of these frozen heads.


## AC1 — anonymous actual coefficient consumer (claim 7463565451)

Path: `CriticalEmbedding/ThirdBatch09/SmoothedComparisonCoefficientChecks.lean`. Public names added: zero. Complete no-body file 4446 UTF-8 bytes including its final LF; SHA256 `bab997b3efb3a20b8cdbe459fc769d01b11b9f91e287d07c820ddfa54cfbf763`, Git blob `328a5a4f1c9bbe98dd39bcb2466fb2943de697ed`.

```lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonShapeFloor
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.ThirdBatch09.TransportedShapeRowJets
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Installation.FirstJetClass Installation.PolarGap Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

example (q L : ℕ) (P T B₀ a R α : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (ha : 0 < a) (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (M₀ J : ℕ) (P' T' Hf : ℝ), 0 ≤ P' → 0 ≤ T' →
      ∃ KH : ℝ, 0 < KH ∧ ∃ KP : ℝ, 0 < KP ∧
      ∀ (V Rold : Fin q → ℝ) (Tf : ℝ) (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ),
        0 < μ → μ ≤ 1 → 0 < b → b ≤ 1 → (σ : ℝ) ≤ b → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ F → ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ ρ) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ max 3 (J+2),
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ if k ≤ 3 then P else P') →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ max 3 (J+2) →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ (if k ≤ 3 then T else T')^k) →
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      (∀ y ∈ O, fderiv ℝ f y ∈ firstJets B₀ a ∧
        ‖iteratedFDeriv ℝ 2 f y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f y‖ ≤ R) →
      WeightedJetBound J σ O (ShapeResponse.rawHessian f) Hf →
      ∀ ν : Fin q → X → Y, (∀ i, ContDiffOn ℝ ∞ (ν i) O) →
        (∀ i, ∀ y ∈ O, ν i y ∈ firstJetNormal (fderiv ℝ f y) ∧
          ‖ν i y‖ ≤ R ∧ ‖fderiv ℝ (ν i) y‖ ≤ R) →
        (∀ i, WeightedJetBound J σ O (ν i) (V i)) →
        (∀ i, WeightedJetBound J σ O (NewBatch09.normalizedNormalShapeRow μ f (ν i)) (Rold i)) →
        (∀ y ∈ O, ∀ v : E q, α * ‖v‖ ≤ ‖NewBatch09.normalRowSynthesis μ f ν y v‖) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      let νnew := fun i : Fin q => ShapeResponse.transportedColumn f u μ (ν i)
      let Q := fun i : Fin q => 2 ^ J * KP * V i
      let Ri := fun i : Fin q => Rold i + 2 ^ J * Q i * Hf + 2 ^ J * (V i + Q i) * (KH * ρ)
      ∀ forcing : X → X →L[ℝ] X →L[ℝ] ℝ, ContDiffOn ℝ ∞ forcing O →
        WeightedJetBound J σ O forcing Tf →
        ContDiffOn ℝ ∞ (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing) O ∧
          WeightedJetBound J σ O (NewBatch09.inImageNormalCoefficient μ fbar νnew forcing)
            (NewBatch09.halfCoefficientJetBudget J (α / 2)
              (Real.sqrt (n : ℝ) * ∑ i, Ri i) (Real.sqrt (n : ℝ) * Tf))
```

### Frozen semantic boundaries

The radius precedes every future kernel/jet grade, high observer price and high old Hessian price. The single actual observer table uses the low prices through degree three and future high prices above that degree. It extends through max(3,J+2), including J=0. KH and KP follow the future numerical prices and precede all physical scales and actual fields. The exact three remaining old weighted tables are Hf, V and Rold; forcing retains its genuine infinity regularity and Tf price. No new Hu, du(J+1), Ri, new-row infinity regularity or new floor is an input. The conclusion concerns the same actual coefficient with both sqrt(n) conversions and does not infer an in-image equation or Q04.


## PI1: actual physical stress criterion and canonical strain consumer

Claim 7464743439. One public theorem in `PhysicalStressImage.lean`, one anonymous consumer in `PhysicalStressImageChecks.lean`, zero new definitions. Both blocks include their full imports, namespace, section instances and complete proof-free declarations. The 1496-byte producer has SHA256 `9d9c59029c12030a76c6c52eabd07e5c20e0611e9cdf65a67df66f4aecb58341` / Git blob `e2231fa9a88ef578988953ae95b89b69aa590424`. The 1905-byte consumer has SHA256 `cceecf3ff9f083d5ea84364032afd1a64b70e2bd2fcbc0c73f5b1c9f906c874d` / Git blob `13ad4e0abb576cd9f3e6bbe9c8fe2e225fb089a0`. There is no ellipsis or suppressed hypothesis.

### Public producer

```lean
import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem native_row_image_iff_physical_stress_annihilation
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y = e x) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n →L[ℝ] E n →L[ℝ] ℝ)
    (hW : W.toLinearMap₁₂.IsSymm) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
    bilinearEntries n W ∈ (normalRowEntryMap μ f U y).range ↔
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend W.toLinearMap₁₂ hW.eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0
```

### Same-comparison anonymous full-strain recipient

```lean
import CriticalEmbedding.ThirdBatch09.PhysicalStressImage
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff BigOperators
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

example
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (O : Set (E n)) (hO : IsOpen O)
    (hchart : MapsTo (fun y : E n => c + (s : ℝ) • y) O e.target)
    (hW : ContDiffOn ℝ 1 W O) (hsym : ∀ y ∈ O, (W y).toLinearMap₁₂.IsSymm)
    (hU : ∀ i, DifferentiableOn ℝ (U i) O) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    (∀ i, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ f (U i)) O) →
    (∀ y ∈ O, Function.Injective (normalRowEntryMap μ f U y)) →
    (∀ y, ∀ hy : y ∈ O,
      let x := e.symm (c + (s : ℝ) • y)
      let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend (W y).toLinearMap₁₂ (hsym y hy).eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0) →
    EqOn (fun y => μ⁻¹ • normalMixedTensor f
      (fun z => ∑ i, (inImageNormalCoefficient μ f U W z) i • U i z) y)
      (fun y => -W y) O
```

The body will produce the actual image hypothesis from the displayed physical stress readings. The same native F, the same columns and the canonical coefficient remain in the output. The chosen-column joint kernel is not silently replaced by all-normal ker II. No support extension or global manifold update is asserted.


## PI2: complete actual normal columns identify the true physical kernel

Claim 7465193850. The public producer is `FullNormalStressKernel.lean`; the one anonymous recipient is `FullNormalStressKernelChecks.lean`. No new definition or second image criterion is introduced. Full imports, namespace, instances, all binders and the complete conclusions are included. The public no-body head is 1342 UTF-8 bytes, SHA256 `9ecc18f2b29260e6ed0c2394dbb860126963c596e4c7389163e83a7b031d529a`, Git blob `34b580f384e03f32b82356594771615c5704ba30`. The anonymous no-body head is 2010 bytes, SHA256 `2b3d317dbd9786a56167e31d2b5a173785292be194d030ac6ee33bf5bfeb5d20`, Git blob `672f81061226b6ed72e517fb5076f043114d8c0d`.

### Public physical kernel identification

```lean
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import GlobalEmbedding.Paper.ImmersionNormalRank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem full_normal_row_readings_zero_iff_true_second_form_zero
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (_he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) (hcount : q = p - n) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x) →
    (∀ i, U i y ∈ normalSpace (I := 𝓘(ℝ, E n)) F x) →
    Function.Injective (normalRowEntryMap μ f U y) →
    ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
      (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) ↔
        trueSecondForm F hF x Q = 0
```

### Same-comparison canonical field and full negative strain

```lean
import CriticalEmbedding.ThirdBatch09.FullNormalStressKernel
import CriticalEmbedding.ThirdBatch09.PhysicalStressImage
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain

noncomputable section
open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff BigOperators
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

example
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (hcount : q = p - n) (O : Set (E n)) (hO : IsOpen O)
    (hchart : MapsTo (fun y : E n => c + (s : ℝ) • y) O e.target)
    (himm : ∀ y ∈ O, Function.Injective
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F (e.symm (c + (s : ℝ) • y))))
    (hW : ContDiffOn ℝ 1 W O) (hsym : ∀ y ∈ O, (W y).toLinearMap₁₂.IsSymm)
    (hU : ∀ i, DifferentiableOn ℝ (U i) O) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    (∀ i, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ f (U i)) O) →
    (∀ y ∈ O, Function.Injective (normalRowEntryMap μ f U y)) →
    (∀ y, ∀ hy : y ∈ O,
      let x := e.symm (c + (s : ℝ) • y)
      let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
      ∀ Q ∈ (trueSecondForm F hF x).ker,
          symmetricBilinearDescend (W y).toLinearMap₁₂ (hsym y hy).eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0) →
    EqOn (fun y => μ⁻¹ • normalMixedTensor f
      (fun z => ∑ i, (inImageNormalCoefficient μ f U W z) i • U i z) y)
      (fun y => -W y) O
```

The public conclusion is a pointwise kernel equivalence and carries no W or symmetry premise and no nonzero-amplitude premise. The anonymous recipient separately retains PI1's mu nonzero, symmetry and regularity assumptions. Both use the same F and actual chart point, and the recipient has the same given U, W, canonical coefficient and -W output as the prior PI1 recipient. The supplied annihilation on ker(trueSecondForm) is an explicit remaining upstream obligation. No restricted held family is silently treated as a complete normal frame.


## PI3 frozen complete heads

Claim 7465852355; mathematical and import scope as displayed below. These are no-body specification texts, not accepted Lean modules.

### Public producer

1058 UTF-8 bytes; SHA256 `6edcc3f3a75dc0703d6ff7d884eecb99e5a4acb4e331b57ec0c7e7e7124a4652`.

```lean
import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem native_row_count_le_finrank_true_second_form_range
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (normalRowEntryMap μ f U y) →
      q ≤ Module.finrank ℝ (trueSecondForm F hF x).range
```

### One anonymous consumer

1156 UTF-8 bytes; SHA256 `fb6c6c4699510d5c172746d31cd426e9661ce3176da7ab113185474643910754`. It has three actual imports. The sole-import wording in the claim was explicitly corrected by Issue comment 7465859648; this header never changed.

```lean
import CriticalEmbedding.ThirdBatch09.NativeRowTrueRank
import CriticalEmbedding.Foundations.Phase1.Interfaces
import Upgrade.ProtectionSupported

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

example
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) (hcount : q = p - n) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x) →
    Function.Injective (normalRowEntryMap μ f U y) →
    Function.Surjective (trueSecondForm F hF x) ∧
      (p = criticalDim n → Module.finrank ℝ (trueSecondForm F hF x).ker = n)
```

## T3.09.WSR1.RC — anonymous refined positive-order row consumer

Claim 7472818205. Exact header: 1595 UTF-8 bytes, 31 lines, SHA256 b052b61dea148b680f91a99889dc8d4ec4da41a92e2c2b23e5a0e6ef50b54850, Git 5e2624d70181c95153283b38bb9642d7c6d4a7c8. Intended canonical path `RefinedShapeRowChecks.lean`; phase-one archive `verification/refined-shape-row-phase1-01/`. No proof body or canonical file exists at this phase. The two imported modules are prior archived candidates, with their existing acceptance unchanged.

```lean
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.ThirdBatch09.TransportedShapeRowJets

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.FirstJetClass Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

example (p : ℕ) (hp : 1 ≤ p) (B a Hf Hu : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V Rold b μ : ℝ), 0 < b → b ≤ 1 → 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (f u ν : X → Y),
        ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O → ContDiffOn ℝ p ν O →
        (∀ x ∈ O, fderiv ℝ f x ∈ firstJets B a) →
        (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a / 12) →
        (∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x)) →
        (∀ j ≤ p, ∀ x ∈ O,
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) x‖ ≤ Hu ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j ν x‖ ≤ V ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (NewBatch09.normalizedNormalShapeRow μ f ν) x‖ ≤ Rold) →
        let Q := 2 ^ p * K * V
        ∀ x ∈ O,
          b ^ (p - 1) * ‖iteratedFDeriv ℝ p
            (NewBatch09.normalizedNormalShapeRow μ (f + μ • u)
              (ShapeResponse.transportedColumn f u μ ν)) x‖ ≤
            Rold + 2 ^ p * Q * Hf + 2 ^ p * (V + Q) * Hu
```

The natural subtraction j−1 includes unweighted j=0,1. K precedes V,Rold,b,μ and all fields; ν retains only C^p. The auxiliary η is constructed inside the future proof. Its p-th power gives the target b^(p−1), while the first-array derivative shift pays WPR1's extra order. Empty O is allowed: introduce the final x∈O before deriving the four nonnegative budget signs. This head neither changes the existing WPR1/WSR1 statements nor claims a full-array/forcing equation. Implementation may begin only after this phase's successful main publication and dual fresh full POST; native proof/type/axiom gates remain separate.

### WSR1.RC same-head implemented candidate

The phase-one 1595-byte interface above is the exact prefix of the 7600-byte source in `verification/refined-shape-row-candidate-01/RefinedShapeRowChecks.lean.txt`. No head edit occurred. The implementation remains one anonymous example, zero new public names and zero in-source print directives. It adds the 6005-byte proof-and-context-closing suffix after the frozen head.

The separate 7916-byte query changes only byte interval [404,411) from `example` to a private theorem binding and inserts a 281-byte six-command query block at renamed-text offset 7596. Reverse deletion of [7596,7877) and restoration of [404,446) returns all 7600 original bytes. `same-body-query.json` records exact identities and proof intervals. Actual full printed type, standard-axiom sets and successful native exits are still null; the private query is a prepared check, not a public interface.

## T3.09.HG1.R — one named refined Hessian corollary (phase one)

Registered at 7473569432. The following complete 2592-byte fragment is the fixed no-body contract for `RefinedSmoothedComparisonHessianJets.lean`; it adds no installed declaration yet. Source SHA256 5ce0b558639d8e67ac001280811dc91a40040a56525655e44d383e1899eb8924; Git7cd680656dd93238252d35119cb3440396e58664.

```lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_smoothed_comparison_refined_hessian_jets
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      ∀ j ≤ J, ∀ y ∈ O,
        b ^ (j-1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ ≤ K * B
```

Apart from import/name, removal of σ and σ≤b, and the refined numerical conclusion, all old HG1 binders and actual-operation let fields match literally. The output retains true K*B with K selected before B and later data. j=0 uses HG1 grade zero; j=k+1 uses the public unrelaxed smoothing gain and the same u=w−w(0). No auxiliary public name or stronger operation premise is planned. Actual proof, type and axioms are pending; this phase's main and dual full POST gates must precede body work.

## HG1.R candidate: exact frozen contract retained

`verification/refined-smoothed-hessian-candidate-01/RefinedSmoothedComparisonHessianJets.lean.txt` is 7834B, SHA256 b172a921b69a77e7bf14b63745cd0fc0192c9bd85faec2d039a4c12a50fc265a. Its first 2592B are exactly the published interface; the sole import, all binders, let-bound actual maps, and all boundary cases are unchanged. The 5242B suffix contains one proof body and no auxiliary declaration. This is archived source, not an installed canonical module.

The separate 608B probe imports the named module and requests full type plus axioms for the new producer, original HG1 and chartSmoothing_displacement_high_gain. It contains no theorem copy or private replacement. Future provider/source resolution must identify the exact candidate and actual pinned dependencies before a query can count. Full print settings precede all six events; missing or truncated events do not count as an empty axiom set. The allowed baseline remains propext, Classical.choice and Quot.sound. All actual type, axiom and exit fields remain null.

## WPR1.A selected no-body signature

Claim 7474326814. Proposed file `WeightedPolarResponseAmplitude.lean`; one planned public producer, no body or native acceptance in this phase. The complete 1028B head below is byte-identical to `verification/weighted-polar-amplitude-phase1-01/interface.lean.txt`.

```lean
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => X →L[ℝ] Y

theorem exists_weighted_frameResponse_jets_of_amplitude
    (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (A H : X → Frame),
        ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖A x v‖) →
        (∀ x ∈ O, ‖H x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O A M →
        WeightedJetBound (J + 1) σ O H (M * ρ) →
        JetBudget J σ O O (NormalResponse.frameResponse A H μ) (K * ρ)
```

The original a/12 guard remains explicit. K may depend on n,N,J,a,M, but the accepted rho interval does not depend on the later grade or fields. The whole response retains the same perturbation and is not replaced by a linear surrogate. Actual input/source resolution, original WPR1 native acceptance and six complete future type/axiom events remain required. The archive's unselected small-amplitude draft is design history only.

## WPR1.A implementation identity and HG1.RG frozen interface

WPR1.A source: 4561 bytes, Git af4a2d3dfa7259d9204d595a951afda2d04a6348. The exact 1028-byte head (Git f863ec633a0a2e38d2aa518b1903518fc04c5719) is unchanged. There is one named source theorem and no auxiliary declaration. The original 576-byte public-import query stays immutable; its 660-byte execution copy only inserts an 84-byte pretty-printer block. The original HG1.R 608-byte query similarly gives a 692-byte execution copy. Both inverses, six-event lists and provider identities are archived. None has actual output in this snapshot.

HG1.RG planned name: CriticalEmbedding.ThirdBatch09.exists_smoothed_comparison_weighted_gradient_jets. Exact head: 2636 bytes / 45 LF, SHA256 9c8d54dd5d09ef547c784d4bb9bb8df6014dc42a55805cf56c79df532beb12d2, Git 93e5b729858fbbf5bdf1dd14a0164321ba9402dc. It is obtained from the original HG1.R head by four recorded replacements, keeping the real manifold, chart, smoothing and displacement binders. It adds positive sigma and the explicit k<=J weight compatibility, then returns ContDiffOn infinity du O and JetBudget (J+1) sigma O O du (K*B). No F or D smoothness, mu<=1, s<=1, nonempty O or center-in-O assumption is added. The interface stays bodyless in its phase-one archive.

The compiled-provider view remains unverified. Four exact existing/candidate source mappings are prepared for the existing external queue; a temporary overlay is not canonical installation or proof acceptance.

## Unchanged contracts after the first Colab diagnostic

Existing WPR1, HG1, WPR1.A, HG1.R and HG1.RG declarations keep all their imports, binders and conclusions. Their revised source byte counts are 8667, 10075, 4575, 8154 and 7707 respectively. The WPR1/HG1 normalized statement heads are 1052/2865 bytes; the latter includes a terminating LF replacing the same-line proof delimiter and is not a literal file prefix. The newer heads remain literal 1028/2592/2636-byte prefixes. Queries are separate and unchanged.

HG1.RG returns smooth du and its grade J+1 weighted table at K*B on the same O. Setting B=rho may feed the actual H=du table to WPR1.A only after supplying the same old A table, lower reserve and true low slope guard. The final-scale handoff in `verification/smoothed-comparison-weighted-gradient-candidate-01/evidence.json` preserves the low-guard-before-higher-prices order. Main-chain existence and physical sequence conditions remain explicit inputs.

## Phase 2 existing C: scheduled embedding from one returned field

The existing C node exposes `scheduled_embedding_of_same_return_estimates` in `ScheduledReturnAssembly.lean`. This is the independently checked former anonymous endpoint interface with only its declaration name changed. All binders and the same-map conclusion are preserved. The actual pair, incoming identity, joint return estimates, eventual component prices, quotas and height budgets remain application obligations. Neither `hres` nor `hgraded` is an input; both will be derived from the same physical history. This interface is frozen before its proof body.

```lean
import CriticalEmbedding.ThirdBatch09.ScheduledChartJets
import CriticalEmbedding.Endpoint.ScheduledNativeSeries

noncomputable section
open Filter Manifold Bundle Topology Set IsManifold GlobalEmbedding.Offline
open scoped ContDiff NNReal ENNReal
namespace CriticalEmbedding.ThirdBatch09
open Convergence Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

theorem scheduled_embedding_of_same_return_estimates {S : Type v}
    (g auxiliary : Reference.Draft.Metric n M)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) (state : ℕ → S)
    (position : S → M → V) (move : ℕ → S → S → M → V)
    (hstep : ∀ j x, position (state (j + 1)) x = position (state j) x +
      move (stageIndex entry j) (state j) (state (j + 1)) x)
    (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hquota : Summable quota)
    (quotaAtEntry : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r)
    (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 < μ)
    (returnMap Fstar Wold : ℕ → M → V)
    (D : ℕ → SymmetricTensorSection (I := IM) (M := M))
    (pair : ℕ → (M → V) × SymmetricTensorSection (I := IM) (M := M))
    (hmove : ∀ j, move (stageIndex entry j) (state j) (state (j + 1)) = μ • returnMap j)
    (hinstalled : ∀ j, position (state j) = Fstar j + μ • ((s : ℝ) • Wold j))
    (hbar : ∀ j, ContMDiff IM IV ∞ (Fstar j + μ • ((s : ℝ) • (pair j).1)))
    (herr : ∀ j, ContMDiff IM IV ∞ (((s : ℝ) • Wold j) - (s : ℝ) • (pair j).1))
    (material : M → OpenPartialHomeomorph M (E n))
    (hmaterial : ∀ x, material x ∈ maximalAtlas IM ∞ M) (hx : ∀ x, x ∈ (material x).source)
    (native : M → ℕ → E n → V) (c : M → E n) (P O : M → Set (E n))
    (hP : ∀ x, IsOpen (P x)) (hPx : ∀ x, material x x ∈ P x) (hO : ∀ x, IsOpen (O x))
    (hscale : ∀ x, MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c x)) (P x) (O x))
    (hnative : ∀ x j, ContDiffOn ℝ ∞ (native x j) (O x))
    (hid : ∀ x j, EqOn (returnMap j ∘ (material x).symm)
      (fun z ↦ (s : ℝ) • native x j ((s : ℝ)⁻¹ • (z - c x))) (P x))
    (β : ℕ → ℝ) (hβpos : ∀ r, 0 < β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (hvalue : ∀ x j, ∀ z ∈ O x, ‖native x j z‖ ≤ C (stageIndex entry j) * h j ^ (2 / 5 : ℝ))
    (hvelocity : ∀ x j, ∀ z ∈ O x,
      let r := stageIndex entry j
      NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
        (O x) z (h j ^ (blockExponent r + 2 * β r)) (native x j) (C r * h j ^ (2 / 5 : ℝ)))
    (hin : ∀ j x, (μ ^ 2)⁻¹ • Installation.originalResidual g (position (state j)) x =
      h j • (D j).val x)
    (hprices : ∀ x : M, ∀ k l : Fin n, ∃ Λ : ℝ, ∀ᶠ j in atTop,
      let e := material x
      let z := e x
      let v := EuclideanSpace.single k (1 : ℝ)
      let w := EuclideanSpace.single l (1 : ℝ)
      let r := stageIndex entry j
      let m := Checks.outputGrade (blockExponent r)
      let ε := blockExponent r / 2048
      let uIn := h j ^ incomingExponent (stageIndex entry) β j
      let Fbar := Fstar j + μ • ((s : ℝ) • (pair j).1)
      let Werr := ((s : ℝ) • Wold j) - (s : ℝ) • (pair j).1
      let Dbar := (pair j).2
      ContDiffAt ℝ (0 : ℕ) (chartBilinCoefficient e (D j).val v w) z ∧
      ContDiffAt ℝ (0 : ℕ) (chartBilinCoefficient e Dbar.val v w) z ∧
      ∃ CT R A : ℝ, 0 ≤ CT ∧ 0 ≤ R ∧ 0 ≤ A ∧
        ‖chartBilinCoefficient e ((D j).val - Dbar.val) v w z‖ ≤ CT * h j ^ (ε * (m : ℝ)) ∧
        ‖chartBilinCoefficient e (comparisonResidual (I := IM) (h j) μ Dbar Fbar (returnMap j)) v w z‖ ≤
          R * h j ^ (2 + 1/8 : ℝ) ∧
        ‖fderiv ℝ (Werr ∘ (e.symm : E n → M)) z‖ ≤
          A * uIn^2 * h j ^ (ε * ((m + 2 : ℕ) : ℝ)) ∧
        (CT + R + 2 * (‖v‖ * ‖w‖) * (2 : ℝ)^m * A * C r) * h j ^ (1/64 : ℝ) ≤ Λ)
    {a : ℕ} (project : V →L[ℝ] E a) (ρ : ℝ)
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ)
    (budgets : Endpoint.AmbientIncrementBudgets auxiliary
      (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) ρ derivativeCost valueCost)
    {cb db : ℝ} :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (position (state 0) x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ‖project‖ * ρ < cb → 2 * (‖project‖ * ρ) < db →
    let P := fun x ↦ position (state 0) x +
      ∑' j, move (stageIndex entry j) (state j) (state (j + 1)) x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂)
```

The third HG1.R candidate only changes local elaboration setup: its original theorem statement is unchanged, and the existing standard operator-seminorm instance is prioritized before that statement. The independent `RefinedHessianContract.lean` imports the real provider and applies it to the original quantified contract. No extra typeclass premise is introduced.

## Phase 2 existing PI3.C public consumer

The original frozen anonymous consumer is exposed under the following name in `NativeRowTrueRank.lean`. Every quantified parameter and the original proof are retained; this is the existing PI3.C node. It supplies pointwise surjectivity of the true second form for the same map and native rows. The normal-valued stress row, its smooth bundle structure and the original stress-projection APIs remain the actual downstream objects.

```lean
theorem true_second_form_surjective_and_critical_kernel_finrank_of_full_native_rows
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (z : e.target)
    (μ : ℝ) (U : Fin q → E n → E p) (hcount : q = p - n) :
    let x := e.symm (z : E n)
    let y := (s : ℝ)⁻¹ • ((z : E n) - c)
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E p) F x) →
    Function.Injective (normalRowEntryMap μ f U y) →
    Function.Surjective (trueSecondForm F hF x) ∧
      (p = criticalDim n → Module.finrank ℝ (trueSecondForm F hF x).ker = n)

```


## Phase 2: names for original PI1.C and PI2.C

The original consumer heads and bodies are preserved, replacing only the anonymous declaration keyword by these public names in the existing producer files:

- `CriticalEmbedding.ThirdBatch09.inImage_normal_strain_eqOn_of_physical_stress_annihilation` in `PhysicalStressImage.lean`.
- `CriticalEmbedding.ThirdBatch09.inImage_normal_strain_eqOn_of_true_second_form_annihilation` in `FullNormalStressKernel.lean`.

The same `f = nativePosition (F ∘ e.symm) c s`, `U`, `W` and `inImageNormalCoefficient` occur in the hypotheses and full `EqOn` conclusion. PI1.C accepts annihilation on the actual selected-column joint kernel. PI2.C retains the actual differential injection, complete normal count and entry injection to use annihilation on the actual `trueSecondForm` kernel. Neither consumer produces the genuine forcing or a support/gluing estimate. Both retain the exact `μ⁻¹` normalization and `-W` conclusion. The original producer declarations are unchanged. Native build and actual public axiom queries are pending.


## Phase 2: canonical name for the original AC1 assembly

`CriticalEmbedding.ThirdBatch09.exists_smoothed_comparison_inImageNormalCoefficient_weightedJetBound` resides in the existing `SmoothedComparisonShapeFloor.lean`. The original AC1 statement, including every quantifier and all assumptions on the actual pair, columns and forcing, is retained. The low `ρ` is chosen before `M₀`, `J` and the high observer prices. `KH` and `KP` are then chosen before the actual fields and forcing. The same new synthesis floor and actual transported-row prices feed the original B09 coefficient theorem.

This public name consumes the pre-existing AC1 node. It does not claim the forcing lies in the row image, supply the pure/mixed/mean forcing, establish cross-chart support, or prove a quartic residual. Those mathematical obligations remain in the upstream main chain. Original SF1 keeps its public head. The two scalar-composition sites and AC1's concrete local CLM instances only change elaboration. Native compilation and actual public axiom queries remain pending.


## Phase 2: canonical name for the original WSR1.RC

`CriticalEmbedding.ThirdBatch09.normalizedNormalShapeRow_transport_refined_jetBound` is the original WSR1.RC statement and proof, named inside `TransportedShapeRowJets.lean`. Its `p ≥ 1`, low slope guard, old normality, four refined input tables, same transported column and exact output price are preserved. The constant is chosen before the later budgets, width, amplitude and fields. The auxiliary weight does not enter the public hypotheses.

The positive-order observation-scale gain serves the existing actual mixed-symbol quantitative edge, subject to the separately supplied scale-to-gap relation and complete physical row identification. It is not a zero-order smallness or an inverse/forcing estimate. The original WSR1 producer remains unchanged; both public names are available from the same canonical module. Native validation of the newly named consumer is pending.


## Phase 1: PI1.2 actual shape-map positive-order consumer

This fills the existing physical-row calibration goal in `PhysicalStressImage.lean`; it does not create a new node or occupy another window's source path. The old PI1 and PI1.C public statements remain unchanged. The following complete public head is frozen before its implementation:

```lean
theorem exists_actual_shape_map_jet_bound_of_normalized_row_bounds
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q N r : ℕ) (b μ : ℝ), 1 ≤ r → 0 ≤ b →
      ∀ (Ω : Set (E n)), IsOpen Ω → ∀ (F : E n → E N)
        (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
        (B : E n → S →L[ℝ] E q),
      (∀ y ∈ Ω, ∀ v z : E n,
        B y (j.symm (symmetricSquareProduct (E n) v z)) =
          μ⁻¹ • ((frame y).comp (strength y)).adjoint
            ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
              (fderiv ℝ (fderiv ℝ F) y v z))) →
      let U := fun (i : Fin q) (y : E n) =>
        frame y (strength y (EuclideanSpace.single i (1 : ℝ)))
      ∀ R : Fin q → ℝ,
        (∀ i, ContDiffOn ℝ r (normalizedNormalShapeRow μ F (U i)) Ω) →
        (∀ i, ∀ y ∈ Ω, b^(r-1) * ‖iteratedFDeriv ℝ r
          (normalizedNormalShapeRow μ F (U i)) y‖ ≤ R i) →
        ContDiffOn ℝ r B Ω ∧ ∀ y ∈ Ω,
          b^(r-1) * ‖iteratedFDeriv ℝ r B y‖ ≤ K * ∑ i, R i
```

The constant is chosen before `q`, `N`, the derivative grade and every actual field. The proof must derive the same `B` from the actual `hshape`, not assume an operator identity or derivative budget for `B`. The fixed reading `Jj` has coordinates `Phase1.mixedStressCovector j πa πb`. `hshape` forces each actual row to be symmetric, so the ordered-entry pairing gives `B = entryMap.adjoint.comp Jj` only on the supplied open domain. No inner-product structure on `S`, full-normal spanning, immersion, nonzero amplitude, additional field smoothness or nonempty-domain premise is to be introduced.

The intended price is `1 + ‖Jj‖ * ‖bilinearEntries n‖`, equivalently `1 + ‖Jj‖ * Real.sqrt n`. The same-order finite-sum and fixed-linear-map bounds preserve `b ^ (r - 1)` without dividing by `b` or assuming any lower-order price. Negative row prices are excluded locally by the given inequality at a conclusion point; an empty observation domain adds no premise. The full symbol's carrier block, value/inverse prices and genuine forcing remain upstream. The complete proof is now in the same canonical module with this frozen public head unchanged. The pointwise identity is derived from `hshape`, and the derivative estimate uses only the supplied same-order row prices. Native compilation and the actual public axiom query are pending.


PI1's first actual native build reported two proof-elaboration errors in the original producer: a rewrite under an unreduced function application, and the definitional equality between the curried continuous-linear reading and its linear-map coercions. The canonical source now explicitly changes that same application and closes the same reading equality by reflexivity. Both original public heads, the physical scale factors and all hypotheses remain unchanged.


The next actual consumer build at the older PI1.C revision additionally reported an unresolved scalar-action type in its local native-position smoothness proof. That exact scalar is now written explicitly as `((s : ℝ)⁻¹)`; the identical PI2.C expression is also explicit. The old producer fixes and every public statement are retained. This is a proof-elaboration repair only; neither the new B estimate nor the consumers are marked native-successful.
