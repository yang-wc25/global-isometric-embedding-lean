# MC type repair after the actual first failed build

The first MC Lake run at `7feced08c68e50c63f8d924df8c46480442fe0b4`
exited 1 after 20.76 seconds. Neither the strict phase nor the independent
consumer ran. CutoffMetricForm:30:33 and PhysicalMetricHistory:38:6 each
reported a heterogeneous-addition failure between ChartForm D and
`D →L⋆[ℝ] D →L[ℝ] ℝ`. The five original production files and the exact
runner were archived before this command. The original scope plan is
preserved unchanged. [Failed raw output](Logs/material-metric-first/lake.log)
[Receipt](Logs/material-metric-first/receipts.json)
[Source snapshots](Logs/material-metric-first/source-snapshots.json)

## Exact correction and mathematical identity

Replace every displayed standard full-form term
`(innerSL ℝ (E := D) : Form)` in the four public heads by
`(nativeRealInner D : Form)`. This is a real change in the Lean expression
and is not called a token-identical or alpha-identical header. The original
published `Convergence.Smoothing.nativeRealInner` already has exactly the
required two real-linear slots. Its existing theorem
`nativeRealInner_apply v w` proves, for every pair of vectors,
`nativeRealInner D v w = inner ℝ v w`.
Thus both tensor slots, the represented form, diagonal values and the
standard operator norm remain the intended original ones. No new
definition, norm, mathematical input or axiom is introduced.

The ordinary `innerSL ℝ` was parsed as a continuous sesquilinear map.
Over the real field it evaluates to the same pairing, but its semilinear
representation did not elaborate in the heterogeneous sum. MC1 directly
imports the existing RealGramSmooth module so that the selected real
operator is an explicit dependency; the other modules already reach it.
The private local constant in MC1 and the corresponding body formula in
MC2 receive the same replacement.

An independent static review also found two unqualified occurrences of
`ContMDiffRiemannianMetric` in the MC consumer's first anonymous example.
They are qualified as `Bundle.ContMDiffRiemannianMetric`. The first build
did not reach that consumer, so this is recorded as a preemptive namespace
repair, not as an observed Lean diagnostic. Its standard-form expression
is replaced consistently, and a direct nativeRealInner_apply axiom query
and a two-slot equality consumer certify the actual reused representation.

The root, original reuse agent, proof agent and independent auditor checked
this exact equivalence before editing the four production heads. The
following revised heads retain all original binders, hypotheses and
conclusions apart from that standard-form expression.

```lean
import CriticalEmbedding.Convergence.MetricHistory
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Foundations.Phase1.MetricBounds
import Mathlib.Geometry.Manifold.Riemannian.Basic

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)
local notation "MetricD" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _)

-- MC1a. Source g occurs after the geometric choices. Smoothness, symmetry and
-- strict pointwise positivity are properties of the displayed full operator.
theorem cutoffChartMetricForm_smooth_positive
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    (hrange : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (g : MetricM) :
    let B : D → Form := fun z => ψ z • maximalTensorCoordinates a g.inner z +
      (1 - ψ z) • (nativeRealInner D : Form)
    ContDiff ℝ ∞ B ∧ (∀ z v w, B z v w = B z w v) ∧
      ∀ z v, v ≠ 0 → 0 < B z v v

-- MC1b. A global metric on the true Euclidean tangent bundle, with its actual
-- native readout at every z. Existence keeps the implementation private.
theorem exists_materialMetric_cutoffChart
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    (hrange : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (g : MetricM) :
    ∃ gMat : MetricD, ∀ z,
      maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
        ψ z • maximalTensorCoordinates a g.inner z +
          (1 - ψ z) • (nativeRealInner D : Form)

-- MC2. The complete divided residual of each physical endpoint, including
-- its original g term, agrees as a germ at the specified chart observation.
theorem chartHistoryTensor_eq_of_cutoffMetric_germ
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (P : M → Y) (p : D → Y) (hP : ContMDiff IM 𝓘(ℝ,Y) ∞ P)
    (hp : ContDiff ℝ ∞ p) {z : D} (hz : z ∈ a.target)
    (hone : ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hrep : p =ᶠ[𝓝 z] P ∘ (a.symm : D → M)) :
    chartHistoryTensor gMat μ p (OpenPartialHomeomorph.refl D) =ᶠ[𝓝 z]
      chartHistoryTensor g μ P a

-- MC3 optional. Transport of a supplied numerical full-tensor change budget
-- for the same update, same metric and same forcing. Nphys is an actual
-- smooth physical increment and is compared as a germ on Q.
theorem chartHistoryChange_weightedJetBound_of_cutoffMetric
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys Nphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys) (hNphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    {Q : Set D} (hQt : Q ⊆ a.target) (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (hNrep : ∀ z ∈ Q, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - W z) L

end CriticalEmbedding.NewBatch09
```

This repair does not change the original metric, the true plateau,
same physical representatives or the explicit Nphys germ. The pointwise
lower-bound and source-side gluing boundaries of MATERIAL_METRIC_PLAN.md
remain in force. No MC success is claimed until a new actual finite batch
and independent check pass.
