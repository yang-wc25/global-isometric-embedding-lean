# TO1–3: full tensor prices in fixed physical observing charts

Preimplementation graph. All three production paths are absent at this freeze.
The root and original three direct agents have reviewed both complete public
heads. Only NewBatch09 paths are owned. Current main is
70150979e151dd9d48a52cab7bc8f18721a5ced1; all 495 current Issue comments have
been inspected by ID, including the original owners and new batch claims.
No original Convergence path is edited and no existing smoothing estimate is
reimplemented. The fixed source paper is commit
60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob
c823daa54a9eac94ac2c2fc5926082c84ab415ab. The common observation bundle and
fixed observation cutoffs at TeX 3018–3023 and the actual error transfer at
3521–3555 motivate this missing conversion edge.

## Nodes and ownership

| Node | File under Normal/ | Original owner | Exact new edge |
|---|---|---|---|
| TO1 | PhysicalOverlapBudget.lean | reuse_bridge | Fix two actual maximal charts and a compact observing overlap; choose one price before every section, positive width at most one and incoming price. Transfer the full weighted tensor budget through both tangent slots. |
| TO2 | SupportedObservationBudget.lean | proof | Fix a physical closed support buffer in the installation source and a compact subset of any observation target. Use TO1 on their genuine intersection and the already proved exterior zero germ elsewhere. |
| TO3 | PhysicalObservationChecks.lean | audit | Both complete types, native axiom queries and independent simultaneous-price and nonlinear-transition boundaries. |

Two public theorems, three source files and zero new public definitions.
TO1 feeds TO2, which applies to each of the literal PC errors using the same
constant. Section regularity comes from SE and the published
chartTensorField_contDiffOn. No additional public wrapper for the two errors
or generic coordinate germ is introduced. Root alone compiles finite shared-lock
batches; no agent creates descendants or separate compiler queues.

## Exact reuse and full derivative prices

The original maximalTensorCoordinates_transition already identifies the full
covariant section on the genuine intersection. chartTensorField_eq_maximalCoordinates
identifies the Correction carrier with those continuous original fibers.
The true transition is tau = a composed with d.symm; the observation readout is
(f composed with tau).bilinearComp (D tau) (D tau). Both actual slots remain.
maximalTransition_contDiffOn proves the smooth transition without a global
IsManifold assumption. We derive a germ only privately from that public identity.

The pinned parallelization/globalEmbedding source is
src/Initialization/Initialization/Geometry/CoframeFreezing.lean at
3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, blob
f1b958be48e7e66bd12c96620c8a38fa65f56d53. The package lean_lib Initialization
has srcDir src/Initialization, so the exact import is
Initialization.Geometry.CoframeFreezing. Its public
GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds chooses
bounds even for an empty compact set. Summing the first J+2 nonnegative bounds
and adding one gives B at least one with every order 1 through J+1 bounded
by B to that order on the fixed compact overlap. Nothing depends on the input
section or the future width.

Mathlib norm_iteratedFDerivWithin_comp_le gives the actual composed coefficient
jet of order l the bound l! times P_j times B^l. Here P_j=L delta^(-j),
and 0<delta<=1 makes it a common bound for all source orders at most j.
The published bilinearPullback_jet_le supplies the separate two Leibniz sums.
The already public tensorTransportJetCost records derivatives through j+1
in each Jacobian slot. tensorAtlasSum_le, with a singleton, constant partition
one and the COMPOSED coefficient f composed with tau, packages the factorial,
binomial and two-slot terms into tensorAtlasGainCost j 1 1 B 1 times P_j.
No composition factorial or second Jacobian factor is discarded. Choosing
C=1+sum of those existing nonnegative costs over grades 0 through J works
for every grade; delta^j cancels its same positive inverse power.

TO2 sets Kobs=Bobs intersect d.symm-preimage Kphys before introducing R,
delta or L. d.symm is used continuously only on d.target. Closedness of Kphys
and compactness of Bobs in the Euclidean model give compactness of Kobs;
no Hausdorff or compactness assumption on the physical manifold is added.
Kphys is contained in the installation source, so Kobs is a true overlap.
Outside Kphys, the published chartTensorField_eventuallyEq_zero_off_carrier
gives the complete zero germ and hence every zero jet including grade zero.
The same chosen C applies to the normalized and raw errors, with prices
C*L and C*(mu^2*L). It is not asserted to equal one or to be uniform over
arbitrary noncompact observing sets or all charts without fixed data.

## Mathematical boundaries and verification

Positive widths at most one are explicit and match the small-width use.
A nonlinear transition tau(z)=z+z^3 pulls the constant line metric back to
(1+3z^2)^2; its derivative at z=1 is 48. A uniform first weighted-jet price
independent of an arbitrarily large width is impossible. Even grade zero
is unbounded over the whole line for this transition. Fixed compact geometry
and the width range therefore pay real obligations, not mere type decoration.
The coefficient tensor is general; no symmetry or positivity is needed for
the transport estimate. Empty compact sets, zero-dimensional spaces and L=0
are allowed. Neither a diagonal-only tensor norm nor an invented frame is used.

The actual canonical PC forcing enters the residual with positive mu^2*T;
subsequent contraction still has to identify T with the negative incoming
smoothed deficit or pay their sum. The present coordinate transfer does not
supply this identity, the incoming Q04 exponent, actual simultaneous sampling,
finite covers or the complete global iteration and embedding limit.

Before every compile, archive all three sources and the finite runner. Run
Lake on the complete checks and existing root, then fresh strict source
processes with warningAsError, preserving every actual failure and all
recursive project/control hashes. Independently verify the unchanged
registered heads, full native types and #print axioms. No sorry/admit/custom
axiom, hidden typeclass input or linter disabling. Publish only latest main
with expected_sha and force=false; read all immutable payload contents back.

## TO1 complete head

Reviewed scratch SHA-256 `e9cc32f655c06b74163176d5ba5c22d1793ef1a49f2fdcca8e1f498d7338ac48`.

```lean
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorApproximation
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import Initialization.Geometry.CoframeFreezing

noncomputable section
open Set Filter Manifold IsManifold
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)

theorem exists_chartTensorField_overlap_weightedJetBound
    (a d : OpenPartialHomeomorph M D)
    (ha : a ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (K : Set D) (hK : IsCompact K) (hKd : K ⊆ d.target ∩ d.symm ⁻¹' a.source)
    (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : SectionM),
      ContDiffOn ℝ ∞ (chartTensorField a R) a.target →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 → ∀ L : ℝ,
        WeightedJetBound J δ a.target (chartTensorField a R) L →
        WeightedJetBound J δ K (chartTensorField d R) (C * L)

end CriticalEmbedding.NewBatch09
```

## TO2 complete head

Reviewed scratch SHA-256 `803a5e376d38f2b9149b48dbf2d56500d1aa4ef63959873cb78b5d8298c11e3b`.

```lean
import CriticalEmbedding.NewBatch09.Normal.PhysicalOverlapBudget
import CriticalEmbedding.NewBatch09.Normal.PhysicalErrorReadout

noncomputable section
open Set Filter Manifold IsManifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "SectionM" => TensorSection (I := IM) (M := M)

theorem exists_chartTensorField_supported_observer_weightedJetBound
    (a d : OpenPartialHomeomorph M D)
    (ha : a ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (Kphys : Set M) (hK : IsClosed Kphys) (hKa : Kphys ⊆ a.source)
    (B : Set D) (hB : IsCompact B) (hBd : B ⊆ d.target) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : SectionM),
      ContDiffOn ℝ ∞ (chartTensorField a R) a.target →
      closure {x : M | R x ≠ 0} ⊆ Kphys →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 → ∀ L : ℝ,
        WeightedJetBound J δ a.target (chartTensorField a R) L →
        WeightedJetBound J δ B (chartTensorField d R) (C * L)

end CriticalEmbedding.NewBatch09
```
