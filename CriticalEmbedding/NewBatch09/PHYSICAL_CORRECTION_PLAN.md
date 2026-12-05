# PC1–5: the same supported physical correction and its full tensor error

Preimplementation graph. All five production paths are absent at this freeze.
The root and the original three direct agents have reviewed all five complete
public heads. Current main and all current Issue claims are inspected before
registration and before any production source. Only NewBatch09 paths are owned.
The original Theorem 1 and fixed paper remain unchanged: commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`.

The paper's forcing support and physical observation buffers are explicit
here (including its support statement near TeX 2944–2945 and retained outer
observation cutoffs near 3022–3023). The actual incoming material estimates
are still inputs. This package joins their already established transport
and localization to the same physical increment and genuine global tensor.
It neither supplies Q04's missing estimates nor constructs the full iteration.

## Nodes and ownership

| Node | Production file under `Normal/` | Original agent | Exact task |
|---|---|---|---|
| PC1 | `PhysicalErrorReadout.lean` | reuse_bridge | Two low-level theorems: the full coordinate readout of the actual normalized residual error; zero germ of any genuine tensor outside its physical nonzero-carrier closure. |
| PC2 | `PhysicalTargetBudget.lean` | proof | Extend the supported local Q price to the entire installation target using actual zero germs; retain the identical L, order and width. |
| PC3 | `RawPhysicalChange.lean` | proof | Restore the actual unscaled residual error and its price μ²L, including μ=0, with arbitrary observing chart and set. |
| PC4 | `PlacedPhysicalCorrection.lean` | root | Construct the same Nphys and tensor T, the actual global normalized Err and raw Raw, their physical support closures, installation-target tables and all-observer zero jets outside the physical buffer. |
| PC5 | `PhysicalCorrectionChecks.lean` | audit | Five complete public types, actual native axiom queries and independent scale/sign/zero-scale/coordinate boundaries. |

There are five public theorems, five source files and no new public definitions.
PC1 has two public theorems; PC2, PC3 and PC4 each have one. PC1/2/3 independently
feed PC4, and PC5 consumes the full scope. PC1 reuses original chartTensorField
linearity and the actual inverse tangent slots; PC2 reuses PL1, TL1 and TL4;
PC3 reuses original readout linearity and the existing continuous-linear
**equivalence** iterated-derivative formula. PC4 uses these three leaves,
PL4's actual increment/budget and TL2's genuine smooth tensor section.
MC and PL are already published; TL must be published before this assembly.
No foreign unpublished source is treated as a verified dependency.

## Mathematical choices and exact reuse

All original g, tangent fibers, full ordered slots and operator norms remain.
The literal Nphys is the chart-source indicator of N. The literal T reconstructs
W in both genuine tangent slots on the source and is zero off it. Tlin is just
its original continuous form viewed as the original Correction bilinear form.
No separate coefficient or alternative physical field is chosen.

Set K := closure(a.symm '' Q) in the physical manifold. Set
Rchange := originalResidual g (Fphys+μNphys) − originalResidual g Fphys,
Err := (μ²)⁻¹ Rchange − Tlin, and Raw := Rchange − μ²Tlin.
These are actual global covariant tensor sections, not names for independent
error assumptions. Since originalResidual = g − inducedMetric, the raw
residual target has the **positive** sign +μ²Tlin. A later induced-metric
debit interface uses the opposite sign. Tlin is not divided by μ² a second time.

At μ=0 the actual updated endpoint equals Fphys, so Rchange=Raw=0 whereas
Err=−Tlin may be nonzero inside K. Thus PC3 can include μ=0 by the actual
endpoint identity; the analogous raw reconstruction for arbitrary unrelated
endpoints would require a nonzero scale. Its proof treats that zero case
separately. For nonzero c=μ², the existing
ContinuousLinearEquiv.iteratedFDeriv_comp_left transports every full derivative
without smoothness assumptions on the error. The general continuous-linear-map
version requires differentiability, so it cannot silently replace this argument.
The old NativeAccelerationJets.JetBudget.const_smul needs regularity and is
not the chosen source for this unrestricted producer.

PC2 can use a Q without interior or closedness: at each point of the open
installation target the physical readout is W on a neighborhood. Outside Q,
tsupp N and tsupp W give true zero germs. The real partial chart transports N's
zero germ to Nphys at the inverse physical point. TL4 then annihilates the
original residual change germ. Hence every derivative of the compensated
field vanishes there, and the original nonnegative L extends to the whole
target. PC2 needs neither Q⊆target nor a source buffer nor field smoothness;
PC4 retains PL4's more specific geometry and data because it also constructs
smooth Nphys and T from the actual material input budget.

Outside K, the actual physical Rchange and T are zero at each point.
Their Err/Raw carriers lie in the closed set K; hence their closures do too.
PC1 then gives whole tensor zero germs in every observing chart's true target,
and germ congruence yields every derivative order including zero. This is the
only all-observer numerical-free conclusion. The L and μ²L estimates apply to
the supplied installation chart a. They do not carry unchanged to another
interior observing chart: an inverse chart dilation by 2 multiplies a two-slot
constant tensor reading by 4. Transition derivative prices remain necessary
there, as recorded in the original fixed-chart transfer modules.

The pinned Mathlib and globalEmbedding imports and all Lake controls remain
unchanged. Search found no existing generic actual-covariant-error producer
with these exact source-support and prescribed-metric inputs. Existing scalar
cutoff or special oscillatory-support lemmas remain with their owners. No
additional connectedness, orientability, nonempty or main-theorem compactness
premise is introduced. The physical closure buffer is sufficient, and its
compact construction remains the separate PL3 theorem.

## PC1 full heads

Reviewed scratch SHA `53f9906a8c04c445d709ebc245652d7b8ad54bfceedd9c00085e33b8cb6caf52`.

```lean
import CriticalEmbedding.Convergence.MetricHistory

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

theorem chartTensorField_normalizedOriginalMetricChange [IsManifold IM ∞ M]
    (g : MetricM) (μ : ℝ) (F N : M → Y) (T : SectionM) (a : OpenPartialHomeomorph M D) :
    chartTensorField a
        ((μ ^ 2)⁻¹ • (originalResidual g (F + μ • N) - originalResidual g F) - T) =
      fun z => chartHistoryTensor g μ (F + μ • N) a z - chartHistoryTensor g μ F a z -
        chartTensorField a T z

theorem chartTensorField_eventuallyEq_zero_off_carrier
    (T : SectionM) (d : OpenPartialHomeomorph M D) {z : D} (hz : z ∈ d.target)
    (hout : d.symm z ∉ closure {x : M | T x ≠ 0}) :
    chartTensorField d T =ᶠ[𝓝 z] (fun _ => 0)

end CriticalEmbedding.NewBatch09
```

## PC2 and PC3 full heads

Reviewed scratch SHA `e536cdd8f84aea621bd60f4205ca8c6f2f8f6b441105602eacbd54e6d0745cb9`.

```lean
import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorSupport
import CriticalEmbedding.NewBatch09.Normal.PhysicalChartSupport
import CriticalEmbedding.NewBatch09.Normal.SupportedPhysicalResidual

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

-- Enlarge the observation set using zero germs. Local bounds on Q are
-- supplied directly by PL4 with its genuine original/material metric.
theorem chartSourceTensor_change_weightedJetBound_target
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (g : MetricM) (μ : ℝ) (Fphys : M → Y) (N : D → Y) (W : D → Form)
    {Q : Set D} (hsN : tsupport N ⊆ Q) (hsW : tsupport W ⊆ Q)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ} :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - W z) L →
      WeightedJetBound J δ a.target (fun z =>
        chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
          chartHistoryTensor g μ Fphys a z -
          chartTensorField a (fun x => (T x).toLinearMap₁₂) z) L

-- Restore the original scale, with the same sign of T as the divided
-- residual target. The observing set and observer are both arbitrary.
theorem originalResidual_change_weightedJetBound_of_divided
    (a : OpenPartialHomeomorph M D) (g : MetricM) (μ : ℝ)
    (Fphys Nphys : M → Y) (T : Correction.Phase1.TensorSection (I := IM) (M := M))
    (S : Set D) (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hb : WeightedJetBound J δ S (fun z =>
      chartHistoryTensor g μ (Fphys + μ • Nphys) a z -
        chartHistoryTensor g μ Fphys a z - chartTensorField a T z) L) :
    WeightedJetBound J δ S
      (chartTensorField a (originalResidual g (Fphys + μ • Nphys) -
        originalResidual g Fphys - μ ^ 2 • T)) (μ ^ 2 * L)

end CriticalEmbedding.NewBatch09
```

## PC4 full assembly head

Reviewed scratch SHA `f27ee3494d82fdc60665c4712fe9aa062433989b7060b17e7f647417503ff8ac`.

```lean
import CriticalEmbedding.NewBatch09.Normal.LiftedPhysicalMetricBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorExtension
import CriticalEmbedding.NewBatch09.Normal.SupportedPhysicalResidual
import CriticalEmbedding.NewBatch09.Normal.PhysicalErrorReadout
import CriticalEmbedding.NewBatch09.Normal.PhysicalTargetBudget
import CriticalEmbedding.NewBatch09.Normal.RawPhysicalChange

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology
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

theorem chartSourceTensor_originalResidual_physical_budget
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (g : MetricM) (gMat : MetricD)
    (hmetric : ∀ z, maximalTensorCoordinates (OpenPartialHomeomorph.refl D) gMat.inner z =
      ψ z • maximalTensorCoordinates a g.inner z +
        (1 - ψ z) • (nativeRealInner D : Form))
    (μ : ℝ) (Fphys : M → Y) (F N : D → Y) (W : D → Form)
    (hFphys : ContMDiff IM 𝓘(ℝ,Y) ∞ Fphys)
    (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N) (hW : ContDiffOn ℝ ∞ W a.target)
    {Q : Set D} (hQt : Q ⊆ a.target) (hsN : tsupport N ⊆ Q) (hsW : tsupport W ⊆ Q)
    (hbuffer : closure (a.symm '' Q) ⊆ a.source)
    (hone : ∀ z ∈ Q, ψ =ᶠ[𝓝 z] (fun _ => 1))
    (hFrep : ∀ z ∈ Q, F =ᶠ[𝓝 z] Fphys ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {L : ℝ}
    (hbudget : WeightedJetBound J δ Q (fun z =>
      chartHistoryTensor gMat μ (F + μ • N) (OpenPartialHomeomorph.refl D) z -
        chartHistoryTensor gMat μ F (OpenPartialHomeomorph.refl D) z - W z) L) :
    let Nphys := a.source.indicator (N ∘ (a : M → D))
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    let Tlin : Correction.Phase1.TensorSection (I := IM) (M := M) :=
      fun x => (T x).toLinearMap₁₂
    let K := closure (a.symm '' Q)
    let Rchange := originalResidual g (Fphys + μ • Nphys) - originalResidual g Fphys
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    ContMDiff IM 𝓘(ℝ,Y) ∞ Nphys ∧
      tsupport Nphys ⊆ K ∧
      ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞ (fun x => TotalSpace.mk' Form x (T x)) ∧
      closure {x : M | T x ≠ 0} ⊆ K ∧
      EqOn (chartTensorField a Tlin) W a.target ∧
      closure {x : M | Err x ≠ 0} ⊆ K ∧
      closure {x : M | Raw x ≠ 0} ⊆ K ∧
      WeightedJetBound J δ a.target (chartTensorField a Err) L ∧
      WeightedJetBound J δ a.target (chartTensorField a Raw) (μ ^ 2 * L) ∧
      ∀ (d : OpenPartialHomeomorph M D) (z : D), z ∈ d.target → d.symm z ∉ K →
        (∀ᶠ y in 𝓝 (d.symm z), originalResidual g (Fphys + μ • Nphys) y =
          originalResidual g Fphys y) ∧
        (chartTensorField d Err =ᶠ[𝓝 z] (fun _ => 0)) ∧
        (chartTensorField d Raw =ᶠ[𝓝 z] (fun _ => 0)) ∧
        ∀ k : ℕ, iteratedFDeriv ℝ k (chartTensorField d Err) z = 0 ∧
          iteratedFDeriv ℝ k (chartTensorField d Raw) z = 0

end CriticalEmbedding.NewBatch09
```

## Verification gate and remaining inputs

Root alone performs finite Lake and fresh strict Lean batches under the shared
lock. All five sources and the runner are snapshotted before each attempt.
Every actual recursive project input and the three controls are frozen at
command boundaries. Failed attempts and exact repairs are preserved. Native
axiom closures must contain only standard Lean axioms, with no sorry/admit or
custom axiom. Independent checks include the full scale/sign and μ=0 cases;
pointwise and off-diagonal identities cannot stand in for full tensor germs.

No producer or compile success is asserted at this phase-one freeze. Frame
reserves, actual image membership, same-sample Q04 prices, mean constraints,
iteration-compatible global data and the final prescribed-metric embedding
remain their explicitly recorded upstream or downstream proof obligations.
