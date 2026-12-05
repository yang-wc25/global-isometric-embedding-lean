# MC1–5: the actual prescribed metric in the material chart

Preimplementation graph. All five production paths below are absent at
this freeze. The existing three direct agents and the root have read all
four complete public heads. Fresh main/claim inspection and explicit Issue
registration must precede production. Only this batch's own module paths
are claimed; the original manifold, tensor, metric and convergence owners
retain their modules. No root interface or package pin is changed.

The SM/HC consumers use a smooth positive metric on the Euclidean material
domain. This graph constructs it from the **same independently given metric
on the original manifold**, and identifies each individual physical
endpoint's full normalized residual as a true germ. Merely subtracting two
residuals would cancel the metric and would not certify that endpoint
identity. The new metric's quantitative lower bound is only pointwise,
as needed by its native type; no positive global infimum is assumed.

The fixed paper remains commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
This is the coordinate realization of its prescribed metric and physical
history, not a new hypothesis on the final theorem's metric.

## Dependency graph and ownership

| Node | File / original owner | Exact small output |
|---|---|---|
| MC1 | `Normal/CutoffMetricForm.lean` / reuse_bridge | The literal convex combination of the actual chart pullback and the Euclidean inner product is globally smooth, symmetric and strictly positive on nonzero vectors. |
| MC2 | `Normal/MaterialChartMetric.lean` / proof | Package that same full operator as a genuine ContMDiffRiemannianMetric on the Euclidean tangent bundle and prove its exact native coordinate readout. |
| MC3 | `Normal/PhysicalMetricHistory.lean` / proof | Each smooth actual physical endpoint and its material representative have the same original normalized metric residual as a neighborhood germ on the unit plateau. |
| MC4 | `Normal/PhysicalMetricChangeBudget.lean` / root | For the same actual physical increment and forcing, transport the full existing material residual-change jet budget to the original metric and chart. |
| MC5 | `Normal/MaterialMetricChecks.lean` / audit | Four complete public types, actual standard-axiom closures and independent metric/plateau/physical-support regressions. |

CF1 supplies a cutoff from fixed a,Q before the metric and later compatible
fields. MC1 consumes its range, smoothness and true support. MC2 consumes
MC1. MC3 consumes the exact native readout returned by MC2 and the genuine
endpoint germ, retaining the original g term. MC4 consumes MC3 twice and
the unchanged supplied material budget; the SM/HC producers are the source
of that budget, not an assumed final isometric embedding.
There are four public theorems and no new public definitions.
The metric packaging helper, if useful, stays private.

## Complete signatures fixed before production

The following four heads were read verbatim from the reviewed scratch
draft SHA-256 `3a1310f17b64118525416f2174cf4277c596feb6005c9b876aea413ff2ec2898`.
Its labels MC1a/MC1b/MC2/MC3 correspond respectively to nodes MC1/MC2/MC3/MC4
in the ownership table; the fourth transport theorem is adopted here.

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
      (1 - ψ z) • (innerSL ℝ (E := D) : Form)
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
          (1 - ψ z) • (innerSL ℝ (E := D) : Form)

-- MC2. The complete divided residual of each physical endpoint, including
-- its original g term, agrees as a germ at the specified chart observation.
theorem chartHistoryTensor_eq_of_cutoffMetric_germ
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (innerSL ℝ (E := D) : Form))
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
        (1 - ψ z) • (innerSL ℝ (E := D) : Form))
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

## Exact reuse and proof obligations

1. `Convergence.Smoothing.maximalTensorCoordinates` is the existing full
   operator obtained with the actual backward chart frame in both slots.
   `maximalTensorCoordinates_contDiffOn` gives its smoothness on the true
   chart target. At each target point, the inverse chart derivative is a
   continuous linear equivalence; composing its injectivity with the
   model's fromTangentSpace inverse gives the genuine positive pullback.
   Symmetry follows from the original g. At other points the same pullback
   is still nonnegative on the diagonal. On the target the two nonnegative
   weights sum to one, so their convex combination is strictly positive.
   Outside the target, closed-support containment supplies a zero germ of
   ψ, so the formula is locally the standard inner product. No value-only
   replacement of this zero germ is permitted.

2. MC2 must satisfy the actual Riemannian type, including
   `Bornology.IsVonNBounded` of the strict unit sublevel at every point.
   The already published `Foundations.Phase1.compactMetric_quadratic_bounds`
   is applied to the singleton {z}, yielding c(z)>0. Its lower comparison
   places this sublevel in the ordinary ball of radius sqrt(1/c(z)), as
   already done in `Reference/MetricReserve.lean`. This uses finite
   dimensionality of the prescribed Euclidean model, including dimension
   zero, and does not claim a single positive c on all space. The original
   `metricOfLowerComparison` interface has a stronger global premise and
   is not imposed on the caller. Mathlib's existing vector-space metric
   construction and the actual identity-chart reconstruction provide the
   native tangent-bundle packaging and exact coordinate readout.

3. `chartTensorField_originalResidual_eqOn` is used on the physical chart
   and on the identity chart. On a genuine neighborhood inside the target,
   ψ=1 identifies the **original g term**. Derivative locality identifies
   both complete ordered Gram factors of the same physical endpoint.
   `chartHistoryTensor` multiplies by the same literal inverse square
   of μ. This identity is valid also at μ=0; its later numerical transfer
   consumers retain their separate nonzero-amplitude requirements.

4. MC4 combines the real F and N representative germs to get the same
   updated endpoint, applies MC3 before and after the update and subtracts
   the identical forcing W. Locality of iterated derivatives transports
   the given WeightedJetBound at every observed order. Its grade, width,
   set Q and numerical price L are unchanged. No regularity of W is
   introduced merely to subtract the same function from equal germs.

## Mathematical boundaries and independent review

A singleton value is insufficient for MC3's metric germ. In the identity
real chart, take g=2I, ψ(t)=exp(−Kt²), K>0, and a constant endpoint. The
constructed metric is (1+ψ)I, agreeing with 2I at zero but with second
derivative −2K I. Thus the normalized residuals agree in value at μ=1
while their second jets differ. The existing true plateau cannot be
weakened to pointwise equality.

A closed noncompact material support need not extend continuously across
the boundary of its physical chart. For a sphere minus its north pole,
use standard coordinates on all Euclidean space and the bounded smooth
coefficient sin(z₁). Its oscillation has no limit at that missing pole.
Even a literal canonical normal displacement can exhibit this issue:
for the standard sphere embedding, the radial normal column and forcing
2 sin(z₁) times its nonzero shape row produce coefficient sin(z₁) and the
same oscillating radial displacement. The row has no uniform positive
coordinate floor at infinity; this is a counterexample to inferring
physical gluing from CF alone, not to the paper or to a fully supplied
uniform geometric package.

Accordingly MC4 explicitly receives a globally smooth **actual Nphys**
and its true coordinate representative germ. It neither constructs that
global increment from an arbitrary noncompact coordinate field nor
assumes it equals a desired endpoint by name. Later gluing needs compatible
source support, compact buffers or other genuine geometry. Empty Q,
zero-dimensional models, nonsymmetric forcing and μ=0 in the identity
statements remain allowed. No orientability, connectedness or global
metric lower-bound hypothesis is introduced.

## Verification and continuation

Root alone runs one finite shared-lock Lake and fresh strict batch.
Freeze all five sources and the exact runner before the first command;
freeze the recursively imported project closure and all build controls
before and after each process. Preserve every failed attempt before
repairing. The independent consumer prints the complete public types
and actual axiom closures, and the auditor independently checks source
heads against this plan, all raw hashes, query names and numerical
boundary examples. Do not report completion until real outputs pass.

These nodes leave the physical increment producer, full atlas/scale
compatibility, same-state uniform Q04 estimates, global assembly,
residual-to-zero and the final embedding open. Main's target proposition
is still not a proof. No new agents, descendants, branches, schedules or
automatic wakeups are created; work continues after local validation.
