# CF1–5: one real chart cutoff, actual physical history, and the same normal field

Preimplementation graph. All five production paths listed below are absent
when this document is written. The four public signatures have been reviewed
by the original reuse, proof and independent-audit agents and the coordinator.
Fresh main/claims review and Issue registration precede production. Only
`CriticalEmbedding/NewBatch09/Normal/` is claimed. No original-owner file,
shared interface, Lake configuration, branch or schedule is created or changed.

## The concrete missing edge

The SM package proves the real supported history budget of the same actual
chart smoothing. Its physical consumer still receives globally smooth native
current/comparison/history maps and their true chart germs. Here those maps
are constructed with one common outer cutoff using the original
`Convergence.Smoothing.cutoffCoordinateInput`. A separate equality theorem
shows that modifying the comparison map away from nonzero forcing leaves
both its actual canonical coefficient and its actual normal displacement
unchanged as global functions.

The fixed manuscript is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Its inner/outer
localization windows occur around 2491–2504, and the actual comparison
normality and smoothing history occur around 3531–3559. The scope directly
reuses the project operators and Mathlib's smooth separation theorem.
The original Mathlib/globalEmbedding pins and Lake dependencies are unchanged.

| Node | File / owner | Small verified target and actual reused edge |
|---|---|---|
| CF1 | `Normal/ClosedObservationCutoff.lean` / original reuse_bridge | Mathlib's smooth zero/one neighborhood theorem gives one cutoff and open plateau for a fixed closed Q inside one actual chart target. |
| CF2 | `Normal/CutoffHistoryEndpoints.lean` / original proof | The original cutoffCoordinateInput regularity and physical displacement identity construct three smooth native maps, a global difference identity and both true endpoint germs. |
| CF3 | `Normal/CutoffSmoothingHistory.lean` / root | The unchanged canonical chart smoothing is genuinely smooth; CF2 and SM1/SM2 supply the actual global maps and their supported history-velocity price. |
| CF4 | `Normal/ComparisonGermInvariance.lean` / original proof | Actual first/second derivative germs and the published zero-forcing coefficient formula identify the same global coefficient and displacement. |
| CF5 | `Normal/CutoffHistoryChecks.lean` / original audit | Four full theorem types, actual kernel closures, principal reused exports and independent cutoff/zero-forcing regressions. |

The graph adds four public theorems and no public definition. CF4 is
independent of CF1–3 and only consumes the already published literal
coefficient/displacement definitions. CF3 consumes SM; all production
imports must be published before its own publication. Root is the sole
compiler/uploader. The three existing direct agents remain the complete team.

## CF1: select the common cutoff from fixed geometry

For a fixed actual chart a and a fixed closed Q inside its target, select
psi and the open plateau V first. All later fields, amplitudes and smoothing
widths may then vary subject to these same fixed observations. If a caller
chooses Q from a forcing field, that choice is part of the geometry input;
no uniformity over unrelated future supports is asserted.

Mathlib `exists_contMDiffMap_zero_one_nhds_of_isClosed` is applied to the two
closed sets a.target-complement and Q in the Euclidean model. It produces
zero on a neighborhood of every point outside the target and one on a
neighborhood of Q. The first neighborhood statement yields closed-support
containment via `notMem_tsupport_iff_eventuallyEq`; pointwise vanishing
alone would not suffice. The second produces a single open plateau, then
intersects it with the actual chart target. Hausdorffness, normality and
sigma-compactness are standard instances of the finite-dimensional model.

The observing chart only needs to be a partial homeomorphism at this step.
Q may be empty or unbounded. The original `exists_buffer_cutoff` assumes a
compact inner set and supplies compact support; that different interface
is reused where it applies, without imposing compactness here.

```lean
import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
import CriticalEmbedding.Foundations.Target

noncomputable section
open Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

theorem exists_chartObservation_cutoff
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    (a : OpenPartialHomeomorph M (E n)) {Q : Set (E n)}
    (hQ : IsClosed Q) (hQa : Q ⊆ a.target) :
    ∃ (ψ : E n → ℝ) (V : Set (E n)),
      ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ a.target ∧
      IsOpen V ∧ Q ⊆ V ∧ V ⊆ a.target ∧ EqOn ψ (fun _ => 1) V ∧
      ∀ z, ψ z ∈ Icc (0 : ℝ) 1
```

## CF2: the same three actual coordinate functions

The maximal chart and smooth manifold data are used by the original
cutoff regularity theorem. The same psi is used on Fstar+mu*Wold,
Fstar+mu*SW and Wold-SW. All three are literal cutoffCoordinateInput
functions; none is an unspecified extension or desired output witness.
The global difference identity holds also for mu=0. The endpoint germs
follow from the open plateau, not from pointwise cutoff values alone.

```lean
import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
import CriticalEmbedding.Correction.Phase1.PhysicalDefectBounds
import CriticalEmbedding.Installation.Bridges

noncomputable section
open Set Filter Manifold
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Correction.Phase1
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "V" => E p
local notation "IM" => 𝓘(ℝ, D)

theorem cutoffCoordinateInput_history_endpoints
    (a : OpenPartialHomeomorph M D) (ha : a ∈ IsManifold.maximalAtlas IM ∞ M)
    (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    {G : Set D} (hG : IsOpen G) (hone : EqOn ψ (fun _ => 1) G)
    (Fstar Wold SW : M → V)
    (hFstar : ContMDiff IM 𝓘(ℝ,V) ∞ Fstar)
    (hWold : ContMDiff IM 𝓘(ℝ,V) ∞ Wold) (hSW : ContMDiff IM 𝓘(ℝ,V) ∞ SW)
    (μ : ℝ) :
    let F := cutoffCoordinateInput a ψ (Fstar + μ • Wold)
    let Fbar := cutoffCoordinateInput a ψ (Fstar + μ • SW)
    let Werr := cutoffCoordinateInput a ψ (Wold - SW)
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Fbar ∧ ContDiff ℝ ∞ Werr ∧
      F - Fbar = μ • Werr ∧
      (∀ x ∈ G, F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (a.symm : D → M)) ∧
      (∀ x ∈ G, Fbar =ᶠ[𝓝 x] (Fstar + μ • SW) ∘ (a.symm : D → M))


end CriticalEmbedding.NewBatch09

```

## CF3: produce smooth physical representatives and their actual history price

The outer psi is separate from the chart-smoothing integration cutoffs
theta. The same given psi/plateau is used after the geometric choice in
CF1. Q inside the plateau automatically lies in the actual target: psi=1
puts each point in support psi, hence in its closed support. CF3 derives
this fact before calling SM1. No target-membership output is assumed.

The original chartSmoothing_contMDiff and the actual scaled canonical
kernel produce the smooth SW required by CF2. On Q the literal history
cutoff agrees as a germ with the same uncut smoothing discrepancy. SM1
and SM2 velocity-germ transport therefore give its actual supported H
without a numerical estimate for outer-cutoff derivatives on the shoulder.
This construction permits mu=0; the subsequent divided residual theorem
still keeps its own necessary nonzero-mu hypothesis.

```lean
import CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryBudget
import CriticalEmbedding.NewBatch09.Normal.ChartHistoryGerms
import CriticalEmbedding.NewBatch09.Normal.CutoffHistoryEndpoints

noncomputable section
open Set Filter MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false
variable {n p : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "V" => E p

theorem cutoffChartSmoothing_history_data
    (m J : ℕ) (hJm : J ≤ m)
    (part : SmoothPartitionOfUnity ι 𝓘(ℝ,E n) M univ)
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hpart : part.IsSubordinate (fun i => (e i).source))
    (θ : ι → E n → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (Wold : M → V) (hW : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Wold)
    (a : OpenPartialHomeomorph M (E n)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ a.target)
    {G Q : Set (E n)} (hG : IsOpen G) (hone : EqOn ψ (fun _ => 1) G)
    (hQG : Q ⊆ G)
    (Fstar : M → V) (hFstar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ Fstar) (μ : ℝ)
    (δ : {r : ℝ // 0 < r}) {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hu : 0 < u) (hh : 0 < h) (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {P D B : ℝ} (hP0 : 0 ≤ P) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hL : ∀ z ∈ Q, (part.fintsupport (a.symm z)).card ≤ L)
    (hP : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((part i) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ J+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ a.symm) z‖ ≤ D^k)
    (hbuffer : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      Metric.ball (e i (a.symm z)) (2*b) ⊆ (e i).target)
    (hplateau : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (a.symm z)) (2*b)))
    (hsource : ∀ z ∈ Q, ∀ i ∈ part.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e i (a.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (e i).symm) w‖ ≤ B) :
    let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) part e θ Wold
    let F := cutoffCoordinateInput a ψ (Fstar + μ • Wold)
    let Fbar := cutoffCoordinateInput a ψ (Fstar + μ • S)
    let Werr := cutoffCoordinateInput a ψ (Wold - S)
    let H := uniformMomentCost m L P D 0 B * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ Fbar ∧ ContDiff ℝ ∞ Werr ∧
      F - Fbar = μ • Werr ∧
      (∀ x ∈ G, F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (a.symm : E n → M)) ∧
      (∀ x ∈ G, Fbar =ᶠ[𝓝 x] (Fstar + μ • S) ∘ (a.symm : E n → M)) ∧
      WeightedJetBound J δ Q (fderiv ℝ Werr) H


end CriticalEmbedding.NewBatch09

```

## CF4: the canonical coefficient and displacement are unchanged globally

Only ordinary Function.support W is needed for the comparison-map germs.
At its points, the actual first and nested second derivatives of Fbar1 and
Fbar2 agree. The original nativeSecondFormArray uses precisely those maps,
so its true orthogonal projection, normalized row, synthesis and reading
are the same. The actual half coefficient is then the same. Where W is
zero, the published coefficient-zero lemma applies to both references.
Equality of the coefficient functions gives equality of their same finite
normal sum. No regularity, injectivity, image, floor or normality assumption
is required to identify these two evaluations of the same formula.

```lean
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch09
set_option autoImplicit false

variable {n p q : ℕ}
local notation "D" => E n
local notation "V" => E p
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

theorem inImageNormalCoefficient_displacement_eq_of_comparison_germs
    (μ : ℝ) (Fbar₁ Fbar₂ : D → V) (U : Fin q → D → V) (W : D → Form)
    (hcomp : ∀ x ∈ Function.support W, Fbar₁ =ᶠ[𝓝 x] Fbar₂) :
    inImageNormalCoefficient μ Fbar₁ U W = inImageNormalCoefficient μ Fbar₂ U W ∧
    inImageNormalDisplacement μ Fbar₁ U W = inImageNormalDisplacement μ Fbar₂ U W


end CriticalEmbedding.NewBatch09

```

## Independent mathematical boundaries

A global cutoff does not preserve immersion. For example, on an actual
chart target (-1,1), an outer cutoff vanishes on a neighborhood of any
point outside the target. Multiplying the immersion t↦t by it gives a map
whose derivative vanishes there. In the transition region the derivative
is psi*dF + dpsi*F, so a previously normal column need not remain normal.
The geometric rows, image and common reserve must therefore be used on
the intersection of the original open material window with the actual
plateau. Closed forcing support must remain inside that intersection.
None of these theorems claims preservation on an unrelated larger window.

For general Q, having psi(x)=1 only at its observed points cannot replace
an open plateau in a derivative estimate. On the real line let Q={0} and
psi_K(t)=exp(-K*t^2). It takes values in [0,1] and equals one at zero, but
D²(psi_K*Delta)(0)=D²Delta(0)-2K*Delta(0). A genuine smoothing discrepancy
with Delta(0) nonzero can be obtained from a smooth input bump away from
zero in a region where the fixed nonzero kernel has one sign, using a
real integration cutoff equal to one on the required double-radius ball.
Its original source/width prices stay fixed as K varies. The first-order
velocity price of the outer-cutoff discrepancy then cannot be controlled
by its original fixed H from pointwise cutoff equality alone. This rejects
a shortcut for arbitrary Q; it is not a counterexample to the manuscript.

The CF4 equality requires the same forcing and the same ambient columns.
It compares the literal canonical coefficients, not a chosen solution of
an abstract underdetermined equation. Equality on the forcing support is
not a claim that the two comparison maps agree elsewhere or that arbitrary
normal frames generate the same ambient field.

CF5 will request all four complete public signatures and all four native
axiom closures, plus the actual smooth separation, cutoff regularity,
chart-smoothing regularity and zero-forcing coefficient exports. Independent
anonymous checks target the open-plateau and zero-forcing boundaries. No
new regression name is added. The coordinator runs one finite shared-lock
Lake batch and fresh warnings-as-errors processes, freezing actual project
imports and controls as in SM. Every failed run keeps exact sources,
runner, diagnostics and exit status before an authorized narrow repair.

Still upstream: construction of uniform geometric/source/transition prices,
actual normal image and lower reserve, all Q04 stage estimates, global
manifold correction assembly, residual-to-zero and retained embedding
separation. The metric remains the original independently specified one in
the consuming theorem; the present chart extensions alone do not construct
a global isometric embedding. Theorem 1 remains open and no fatal manuscript
counterexample has been established.
