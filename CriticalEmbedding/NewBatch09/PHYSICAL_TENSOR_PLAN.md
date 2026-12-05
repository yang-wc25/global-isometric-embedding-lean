# TL1–5: genuine physical tensors and locality of the original residual

Preimplementation graph. All five production paths below are absent at the
recorded freeze. The root and the same three direct agents reviewed all five
complete public heads. The source claims and current main are checked before
Issue registration and before implementation. Only NewBatch09 paths are owned.

PL constructs a genuine global physical increment and controls its actual
closed support in the source manifold. The next two complementary edges are
(a) placing the same material forcing in the genuine covariant tensor bundle,
and (b) preserving the full original residual outside the physical increment's
closed support, in any actual observing chart. These do not construct Q04's
finite correction or an iteration sequence. The fixed paper is
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`; the original Theorem 1 is unchanged.

## Nodes, ownership and dependencies

| Node | Production path under `Normal/` | Original owner | Exact output and dependencies |
|---|---|---|---|
| TL1 | `PhysicalTensorSupport.lean` | proof | Literal dependent fiberwise zero extension, exact nonzero carrier, source-complement zero and both full coordinate readouts. Reuses actual chart tensor reconstruction and its inverse. |
| TL2 | `PhysicalTensorExtension.lean` | proof | Genuine Hom-bundle section smoothness and physical carrier closure control. Reuses TL1, original local reconstruction smoothness and the actual smooth zero section. |
| TL3 | `PhysicalResidualGerms.lean` | reuse_bridge | Two public lemmas: original residual equality on nearby physical fibers, then the whole normalized tensor germ in any supplied observation chart. Reuses actual derivative germ congruence, originalResidual and chartHistoryTensor. |
| TL4 | `SupportedPhysicalResidual.lean` | root | The literal update F + μN preserves the original residual germ and every full tensor jet outside tsupport N. Reuses TL3 and the existing zero-germ characterization of topological support. |
| TL5 | `PhysicalTensorChecks.lean` | audit | All five full public heads and native axiom queries, plus independent off-diagonal and physical-support boundary regressions. |

Five public theorems, five source files, no new public definition. TL1→TL2 and
TL3→TL4 are independent subgraphs; TL5 consumes all four producer modules.
The prior PL compact buffer theorem can produce the physical closure premise
from compact coordinate Q inside the true target on a Hausdorff manifold.
PL also bounds tsupport of its actual Nphys by that same physical buffer.
Neither compactness nor that particular N construction is silently assumed
in these general producers. A later consumer will connect their common forcing
and increment to PL's material-change budget; this package does not assert
that complete consumer or any unproved correction estimate.

## Reuse audit and mathematical boundaries

The original Convergence modules already define ChartForm, TangentForm,
maximalTensorReconstruct, maximalTensorCoordinates, chartTensorField and
chartHistoryTensor. Their exact same tangent maps and bilinear slots are used.
`maximalTensorCoordinates_reconstruct_self` is in ChartTensorFrames before
its IsManifold variable; `chartTensorField_eq_maximalCoordinates` likewise
precedes the IsManifold variable in TensorSectionCoordinates. TL1 therefore
retains no global IsManifold assumption. TL2 uses
`maximalTensorReconstruct_contMDiffOn` and
`Bundle.contMDiffAt_zeroSection`, so its IsManifold input is explicit.

Mathlib Set.indicator, Function.support and tsupport have a fixed codomain.
The physical covariant fiber changes with x. Thus T is the literal dependent
function with an if at each x, and its carrier is `{x | T x ≠ 0}`. Its closure
is taken in M. The total-space zero section x↦(x,0) is not a fixed zero point;
its smoothness, rather than ordinary tsupport of the total-space map, is used.
The exact image retains `a.target ∩ support W`; the total inverse chart has
no forced behavior outside its true target. W need not be symmetric. The
source buffer on Q is sufficient for this extension argument, not necessary
for every possible W. Q need not be compact, closed, open or inside the target
in TL2. Nonempty, connected and orientable assumptions are not introduced.

The general derivative-germ proof uses Mathlib
`Filter.EventuallyEq.mfderiv_eq` and `Filter.EventuallyEq.eventuallyEq_nhds`.
The private `mvfderiv_congr_germ` in Reference/PrimitiveMetricIdentity shows
how the canonical fromTangentSpace cancels the fiber cast; its public
primitiveCorrection_outside_tsupport is specific to that oscillatory map
and asserts a pointwise induced metric conclusion. It is not a generic
original-residual germ or all-order chart-jet producer. Both original g terms
are retained in TL3 and TL4. Their IsManifold assumption comes from the
original originalResidual definition. There is no new smoothness premise on
F or N, since actual derivatives are local under equality of germs.

TL3's observation chart need not be the installation chart or belong to the
maximal atlas: inverse continuity on the actual target transports equality
of the very same tensor, with the same two inverseChartTangent arguments.
It makes no estimate of chart derivatives. The true target membership is
retained. TL4 keeps μ arbitrary, including zero with Lean's totalized inverse,
and k ranges over all natural orders including zero.

Independent checks will include a skew form with every diagonal reading zero
but a nonzero off-diagonal reading, and an increment that vanishes at one
point while its derivative Gram changes there. They distinguish full tensor
identity from diagonal-only checking and a true zero germ from a point value.
They are implementation-boundary examples, not counterexamples to the paper.

The pinned Mathlib/globalEmbedding imports and build controls are unchanged.
The local critical-dimension theorem, parallelization and sphere-eversion
assets remain as recorded in the initial reuse inventory; none supplies this
global critical-dimension result by itself. Fresh B10 SectionZeroDerivative
computes a section derivative at a zero point under changing trivializations;
it does not provide the zero-extension or residual-germ conclusions here.

## Complete tensor-extension heads

Reviewed scratch SHA `f9ca26b6d1b23ebca7df93fbdba3e01454d8a2aa9347c0069e8e3b3396d845c2`.

```lean
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Convergence.Smoothing
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D

theorem chartSourceTensor_support_and_coordinates
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M) (W : D → Form) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    {x : M | T x ≠ 0} = a.symm '' (a.target ∩ Function.support W) ∧
      (∀ x ∉ a.source, T x = 0) ∧
      EqOn (maximalTensorCoordinates a T) W a.target ∧
      EqOn (chartTensorField a (fun x => (T x).toLinearMap₁₂)) W a.target

theorem chartSourceTensor_contMDiff_of_support_buffer
    [IsManifold IM ∞ M]
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (W : D → Form) (hW : ContDiffOn ℝ ∞ W a.target)
    {Q : Set D} (hsW : tsupport W ⊆ Q) (hbuf : closure (a.symm '' Q) ⊆ a.source) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    ContMDiff IM (IM.prod 𝓘(ℝ,Form)) ∞ (fun x => TotalSpace.mk' Form x (T x)) ∧
      closure {x : M | T x ≠ 0} ⊆ closure (a.symm '' Q) ∧
      closure {x : M | T x ≠ 0} ⊆ a.source ∧
      EqOn (chartTensorField a (fun x => (T x).toLinearMap₁₂)) W a.target

end CriticalEmbedding.NewBatch09
```

## Complete original-residual locality heads

Reviewed scratch SHA `e72a54b142aafc0c3201d5b77549d4c50032c504e98535a2b9eb96bdfdb78eae`.
The first two belong to TL3; the last belongs to TL4.

```lean
import CriticalEmbedding.Convergence.MetricHistory

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Installation Convergence Convergence.Smoothing
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

-- RS1. Preserve the genuine variable tangent fibers in the output.
theorem originalResidual_eventuallyEq_of_physical_germ
    (g : MetricM) (F₁ F₂ : M → Y) {x : M} (hF : F₁ =ᶠ[𝓝 x] F₂) :
    ∀ᶠ y in 𝓝 x, originalResidual g F₁ y = originalResidual g F₂ y

-- RS2. Consumers that compare two arbitrary representatives can use this per
-- observer. No smooth or maximal-atlas condition on a is necessary for
-- locality of the same original tensor reading on its actual open target.
theorem chartHistoryTensor_eventuallyEq_of_physical_germ
    (g : MetricM) (μ : ℝ) (F₁ F₂ : M → Y) (a : OpenPartialHomeomorph M D)
    {z : D} (hz : z ∈ a.target) (hF : F₁ =ᶠ[𝓝 (a.symm z)] F₂) :
    chartHistoryTensor g μ F₁ a =ᶠ[𝓝 z] chartHistoryTensor g μ F₂ a

-- RS3. The actual update and old endpoint have equal physical and chart
-- germs and equal full operator-valued jets of every order off tsupport N.
theorem chartHistoryTensor_update_jets_off_tsupport
    (g : MetricM) (μ : ℝ) (F N : M → Y) (a : OpenPartialHomeomorph M D)
    {z : D} (hz : z ∈ a.target) (hx : a.symm z ∉ tsupport N) :
    (∀ᶠ y in 𝓝 (a.symm z), originalResidual g (F + μ • N) y =
      originalResidual g F y) ∧
    (chartHistoryTensor g μ (F + μ • N) a =ᶠ[𝓝 z] chartHistoryTensor g μ F a) ∧
    ∀ k : ℕ, iteratedFDeriv ℝ k (chartHistoryTensor g μ (F + μ • N) a) z =
      iteratedFDeriv ℝ k (chartHistoryTensor g μ F a) z

end CriticalEmbedding.NewBatch09
```

## Verification gate

Root alone runs finite Lake and fresh strict processes under the existing
shared lock. Exact five-source and runner snapshots are archived before each
attempt; every failed attempt remains available. The actual recursive project
import closure and three controls are frozen before/after each process.
The independent checker compares the five full heads, all native axiom query
outputs and independent regressions. Only standard Lean axioms are allowed.
No source or compilation success is asserted at this phase-one freeze.
