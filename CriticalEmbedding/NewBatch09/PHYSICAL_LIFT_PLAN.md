# PL1–5: a real physical increment from source-side support control

Preimplementation graph. The five production paths below are absent when
this plan is frozen. The root and all three existing direct agents have
read the four complete theorem heads. Fresh main/claim inspection and
Issue registration precede implementation. Only NewBatch09 modules are
owned here; original chart, manifold, reference and correction modules
remain with their existing owners.

MC transports a material budget to the same prescribed physical metric
when an actual smooth physical increment and its representative germ are
provided. PL constructs that increment as the literal chart-source
indicator. The key input is **a sufficient source-side support buffer for
this local smoothness argument**. It is not claimed necessary for every
possible field: the zero field can extend even when a large chosen Q
touches the source boundary. Keeping the buffer on Q permits geometry to
be fixed before later compatible fields.

The fixed paper and target remain unchanged:
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
The construction realizes its localized physical increment, without an
orientability, connectedness or extra main-theorem compactness premise.

## Nodes and exact reuse

| Node | File / original agent | Small independent target |
|---|---|---|
| PL1 | `Normal/PhysicalChartSupport.lean` / reuse_bridge | Literal indicator support, zero values off the chart source, exact target readout and true coordinate germs. |
| PL2 | `Normal/PhysicalChartExtension.lean` / proof | Smoothness on the whole physical manifold and physical closed-support control from the genuine source-side closure buffer. |
| PL3 | `Normal/CompactChartBuffer.lean` / proof | Compact coordinate Q inside the target, with T2 on the physical space, constructs the closure buffer before N is chosen. |
| PL4 | `Normal/LiftedPhysicalMetricBudget.lean` / root | The literal constructed physical increment has the same original-metric change budget as its actual material increment, with the same forcing and price. |
| PL5 | `Normal/PhysicalChartExtensionChecks.lean` / audit | Four complete heads and native axiom closures, plus actual support/zero/target regressions. |

PL1 uses existing Set.indicator, ordinary support identities and both
partial-homeomorphism inverse laws. PL2 uses PL1, closure monotonicity,
the original contMDiff_of_tsupport and maximal-atlas chart regularity.
PL3 uses compact image under the actual inverse chart and closedness in a
Hausdorff physical space. PL4 uses PL2 and MC4 with the **same** physical
and material objects. The MC producer must be published before PL4 is
published; it is not treated as a foreign unpublished dependency.

Four public theorems and no public definitions are added. The indicator
is already a Mathlib operation; no alternative zero-extension structure
or choice of a new physical map is needed.

## Four complete signatures

The first three heads are from reviewed scratch SHA
`80b6ca91d0693b1ac554589fcd9cad181be15c050fc5fcbfd973c54be62800fe`.
Their proof inputs do not include a global manifold compactness assumption.

```lean
import CriticalEmbedding.Foundations.Target
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Algebra.Support

noncomputable section
open Set Function Filter Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

-- PL1, independent of all smoothness and compactness assumptions. Topological
-- germs follow from a pointwise equality on the entire open chart target.
theorem chartSourceIndicator_support_and_germs
    {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M] [Zero V]
    (a : OpenPartialHomeomorph M X) (N : X → V) :
    let Nphys := a.source.indicator (N ∘ (a : M → X))
    Function.support Nphys = a.symm '' (a.target ∩ Function.support N) ∧
      EqOn Nphys (fun _ => 0) a.sourceᶜ ∧
      EqOn (Nphys ∘ (a.symm : X → M)) N a.target ∧
      ∀ z ∈ a.target, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : X → M)

-- PL2. The chart must be smooth only on its actual source. The target set Q
-- can be unbounded; the closure condition is explicitly in the physical M.
theorem chartSourceIndicator_contMDiff_of_support_buffer
    {n : ℕ} {M V : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : OpenPartialHomeomorph M (E n)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (N : E n → V) (hN : ContDiffOn ℝ ∞ N a.target)
    {Q : Set (E n)} (hsN : tsupport N ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source) :
    let Nphys := a.source.indicator (N ∘ (a : M → E n))
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Nphys ∧
      tsupport Nphys ⊆ closure (a.symm '' Q) ∧
      tsupport Nphys ⊆ a.source ∧
      ∀ z ∈ a.target, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : E n → M)

-- PL3. Compact Q within the genuine chart target constructs the true
-- source-side buffer independently of the future material map N.
theorem chartSourceBuffer_of_compact
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    (a : OpenPartialHomeomorph M X) {Q : Set X} (hQ : IsCompact Q) (hQa : Q ⊆ a.target) :
    IsCompact (a.symm '' Q) ∧ closure (a.symm '' Q) ⊆ a.source

end CriticalEmbedding.NewBatch09
```

The fourth head is from reviewed scratch SHA
`5f525941192985d48d604bb7eee2cf9f0e83804b3586e037224d0e13128f3fc0`.

```lean
import CriticalEmbedding.NewBatch09.Normal.PhysicalMetricChangeBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtension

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

theorem chartSourceIndicator_originalMetricChange_weightedJetBound
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    {Q : Set D} (hQt : Q ⊆ a.target) (hsN : tsupport N ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source)
    (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys ∧
      tsupport Nphys ⊆ closure (a.symm '' Q) ∧
      WeightedJetBound J δ Q (fun z =>
        chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
          chartHistoryTensor g μ Fphys a z - W z) L

end CriticalEmbedding.NewBatch09
```

## Proof obligations and interface boundaries

PL1 proves the ordinary-support equality
`support Nphys = a.symm '' (a.target ∩ support N)`.
The intersection with the **actual target** cannot be discarded: the
total inverse function is unconstrained off that target. The entire
target is open, so its exact readout yields genuine neighborhood
agreement at every observed point. No smoothness or separation condition
on either base space, nor topology on V, enters this leaf.

For PL2, ordinary-support inclusion and closure monotonicity give
`tsupport Nphys ⊆ closure (a.symm '' Q) ⊆ a.source`, where closure is
in the **original physical M**. At each supported point the source is
open, the indicator equals the actual N composed with a, and N is smooth
on the true target. The original support-local manifold smoothness
theorem then supplies global ContMDiff. This proof does not require
Q⊆target, Q closed, Q compact, T2Space M or a global IsManifold instance.
PL4 retains Q⊆target for its original metric-history consumer. PL3 uses
that target containment to construct the buffer in its compact case.

PL3 first proves the actual inverse image is compact using
a.continuousOn_symm on Q. T2Space M makes this image closed, so its
closure remains inside the source by a.map_target. It needs neither
T2Space X nor CompactSpace M. Empty Q is allowed, and noncompact Q
remains available through PL2's explicit buffer. When Q is compact,
PL2 also yields compact support of Nphys by closed-subset compactness.

PL4 does not receive a separate Nphys, its smoothness, or its representative
germ. It constructs all three from the same literal N that appears in
the material metric budget. The unchanged MC consumer uses the same
a, g, gMat, mu, Fphys, F, W, J, delta, Q and L. The same nonnegative L and
every observed derivative inequality therefore survive. The supplied
numerical budget is still an input supplied by the proved SM/HC chain,
and the physical current-position germ remains explicit.
The outgoing forcing remains the original **coordinate** tensor W;
this graph does not assert a new global covariant forcing section.

## Reuse inventory

* Pinned Mathlib `ContMDiff.extend_zero`, generated from extend_one in
  Manifold/ContMDiff/Basic, handles a compactly supported smooth map on an
  open subtype with a Hausdorff physical base. It remains useful for that
  narrower contract. PL2 instead permits a noncompact coordinate window
  under the explicit physical closure buffer and retains the actual chart.
* Pinned globalEmbedding's repair_reference_chart_cutoff_support,
  repair_reference_chart_cutoff_smooth and
  repair_reference_chart_cutoff_coordinates use the same indicator
  convention for a scalar compactly supported eta. ScaledChartBumps
  already implements the compact-image and support-local reasoning for
  a scaled bump. Their geometric pattern is reused with the existing
  Mathlib primitives rather than recreating those operators.
* The local cutoffCoordinateInput goes in the opposite direction, from
  a physical map to a smooth Euclidean representative. CF constructs
  those input representatives; PL constructs a physical increment from
  its supported material representative.

## Why bounded native data do not replace the source buffer

The stronger independent example uses n≥3 and the standard product-circle
embedding of T^n into R^(2n), padded in the allowed R^(criticalDim n).
On a product chart, the first circle has stereographic coordinate z1 on
all R and the others have bounded angular coordinates z'. Choose an outer
cutoff in z' equal to one on the observation window, and the second circle's
unit radial normal U. On that window its actual normalized shape row at
mu=1 is `-dz2 ⊗ dz2`, so this single-row synthesis has full operator lower
bound one. The true frame, row and native finite-order tables are bounded.
With compact angular cutoff chi and forcing
`W = 2 * chi(z') * sin(z1) * shapeRow`, the actual half coefficient is
`chi(z') * sin(z1)`, hence the canonical N is this coefficient times U.
Along z'=0 and z1=pi/2+2pi*k or -pi/2+2pi*k, physical points approach the
same missing point with opposite nonzero increment limits. No continuous
global Nphys can have this chart readout.

This refutes only the proposed shortcut from native bounds and a shape-row
reserve to automatic physical gluing. It is not a counterexample to the
paper's localized buffered construction or to Theorem 1. The finite-order
bounds do not control the physical support frontier. The explicit buffer
in PL2, or the compact sufficient condition in PL3, supplies that missing
geometric information.

## Validation and remaining work

Root alone runs the finite shared-lock Lake and strict batch after
freezing the five sources and runner before its first process. All actual
project imports and build controls are hashed before and after each
command. Preserve each failed attempt before a repair. The independent
audit checks the complete source heads, all raw exits and actual axiom
queries; no compilation success is inferred from a source review.

After PL, globalization of the covariant forcing tensor and exact
off-support invariance of the physical residual remain distinct edges.
There is no claim here of gluing arbitrary overlapping corrections into
one update or of generating the Q04 same-stage budgets. The final global
isometric embedding is still open. Original ownership, the three direct
agents, main-only CAS publication and the absence of schedules or automatic
wakes remain unchanged.
