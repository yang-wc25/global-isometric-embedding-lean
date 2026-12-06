# FB1–2: genuine finite physical updates with all mixed terms retained

Preimplementation graph. Both source paths are absent at this freeze. The root
and original three direct agents have reviewed the one complete public head.
Only NewBatch09 is owned. Main840273db0a38a5a8555462d01ed97ef893b70495 and all
502 current Issue comments have been read, including late IDs. The 126 foreign
paths since our previous publication are synchronized by immutable Git blob;
no existing Lean, root, pin or owned publication changes came from that delta.
One independently authorized local TO consumer lint repair is explicitly
separated in the synchronization record. The original paper remains commit
60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX blob
c823daa54a9eac94ac2c2fc5926082c84ab415ab.

## Minimal graph and ownership

| Node | File under Normal/ | Original agent | Exact task |
|---|---|---|---|
| FB1 | FinitePhysicalChange.lean | proof | The actual original residual change for one finite simultaneous update equals the sum of independently based changes minus all actual mixed cross tensors. |
| FB2 | FinitePhysicalChangeChecks.lean | audit | Full unchanged type, actual kernel queries and concrete repeated/opposite increment and zero/empty boundary consumers. |

One public theorem, two sources and no new public definitions. reuse_bridge
has checked the pinned interfaces, source ownership and every scalar and pair
count. Root coordinates, compiles under the one shared lock and publishes.
No new agents, descendants or automatic wake-ups are created.

The original metric g and same base map F occur in every independent change.
The actual simultaneous endpoint is F+mu times the finite sum of the N_i.
The indexed family is arbitrary, and only indices i<m need smoothness.
Supports may overlap and fields may coincide or cancel. No normality,
injectivity, disjointness, orientation, connectedness or compactness is assumed.
Each pair j<i contributes the existing metricCrossTerm(N_j,N_i), which
already includes both ordered tangent-slot terms. There is no factor one-half.
The deficit convention g minus inducedMetric gives a minus mu squared sign.
No division by mu occurs; zero and negative amplitudes are covered.

## Reuse before implementation

Pinned globalEmbedding3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b exports in
GlobalEmbedding/Offline/RepairMetricIdentity.lean:

- metricCrossTerm, the genuine dependent covariant section with actual target
  tangent casts (line36).
- inducedMetric_add, the full two-map expansion (line92).
- metricCrossTerm_sub_left, linearity expressed by a difference (line109).
- inducedMetric_actual_update, the difference of two actual induced-metric
  increments at arbitrary smooth base maps (line129).

GlobalEmbedding/Offline/ImmersionRescaling.lean:75 exports
inducedMetric_const_rescale, including scale zero. All these are already
compiled public imports. Correction/Phase1/TransferChecks.lean:28 has a more
general scalar-cross lemma, but it is private. We neither export it nor create
a duplicate public wrapper. Polarizing the existing metric-add and scalar
identities proves the one needed equal-scalar cross identity privately.

For a prefix P_k=sum_{j<k} N_j, use the existing actual-update identity at
G=F+mu P_k, S=F and U=mu N_k. Its cross term is C(mu P_k,mu N_k).
The existing add/scaling identities give mu^2 C(P_k,N_k). sub_left at A+B,A
supplies finite first-argument additivity, with the zero case from the same
identity. A finite induction or telescoping then sums all j<k pairs.
No independent derivative data, fresh Gram definition, finite derivative-sum
lemma or generic norm algebra is introduced.

The already public GramOperators.gram_prefix_expansion has the correct
operator algebra. The original Installation/H1SimultaneousHeight germ result
uses special disjoint primitive supports, H1OrthogonalRows has special
horizontal principal jets, and ActualMetricHistory telescopes the changes
between successive maps. None is the present sum of independent SAME-BASE
updates with their actual physical mixed section. The paper's overlapping
packets at TeX3076 and3137–3151 cannot be treated as disjoint in this identity.

## Independent boundaries and verification

Two identical increments have nonzero cross tensor twice their single Gram;
using only their two independent residual changes would miss half the
simultaneous quadratic effect. Opposite increments yield no simultaneous
update, but both independent quadratic changes are nonzero and exactly
cancel against the subtracted cross tensor. Empty and singleton prefixes
have empty cross sums, and zero amplitude leaves the original map unchanged.
The normalized version would require retaining (mu^2)^-1*mu^2 or assuming
mu nonzero; no such unchecked cancellation is included.

This is an exact tensor identity, not a mixed-term estimate or a contraction.
The actual Q04 common election, cross prices and signed comparison target
remain upstream. Both real tangent slots and the same physical maps remain.
Root archives both sources and runner before each finite Lake/fresh-strict
batch, freezes actual recursive project imports and controls, preserves
all actual failures, and checks full native types/#print axioms. No sorry,
admit, custom axiom, hidden typeclass premise or linter disabling. Latest-main
expected_sha/force=false publication and full immutable readback are mandatory.

## Complete public head

Reviewed scratch SHA-256 `77a52a622b22d996a8fa8ec2c75734f70c9b9a823f1efe97851c83c0b937ba8b`.

```lean
import CriticalEmbedding.Installation.Bridges
import GlobalEmbedding.Offline.RepairMetricIdentity

noncomputable section
open Bundle Manifold
open scoped BigOperators ContDiff
namespace CriticalEmbedding.NewBatch09
open Installation GlobalEmbedding.Offline
set_option autoImplicit false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

theorem originalResidual_range_update_eq_sum_sub_cross
    (g : MetricM) (m : ℕ) (F : M → Y) (N : ℕ → M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hN : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i)) (μ : ℝ) :
    originalResidual g (F + μ • (∑ i ∈ Finset.range m, N i)) - originalResidual g F =
      (∑ i ∈ Finset.range m,
        (originalResidual g (F + μ • N i) - originalResidual g F)) -
      μ ^ 2 • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i,
        metricCrossTerm (I := IM) (N j) (N i))

end CriticalEmbedding.NewBatch09
```
