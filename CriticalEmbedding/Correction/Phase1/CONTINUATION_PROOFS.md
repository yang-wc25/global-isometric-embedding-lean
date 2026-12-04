# Correction #8: continued proof development

This continues the published Correction results at `2702bd6b1512ab7adfa2681b82ce519a6db17ba5`.
It does not replace the first-stage reuse inventory. The restored source base was
`30676dd7be8eb291d098ab7e43e70dc29ea32e38`; subsequent work synchronized the full
main tree at `2734904cf1c66bfe4403bc1f542aadd75517e29f`, including Foundations' new
kernel atlas and projection derivatives, and then at
`63c2e913b473876c1bbf22be22d35852e18e70cf`, including Reference's height and
metric-reserve proofs. Every synchronized file was checked
against its Git blob. The paper remains fixed at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`.

Only `CriticalEmbedding/Correction/` is changed. The public entry, Lake files
and root DAG remain unchanged. An unfrozen public DAG does not block these
independently checked leaves.

## New checked proof terms

All declaration names below are in `CriticalEmbedding.Correction.Phase1`.
The eight modules in this first continuation batch contain 37 new public
theorems, each with an actual proof body and an explicit `#print axioms`.

| Module | Exact proved content | Fixed TeX use |
| --- | --- | --- |
| `PhysicalTransfer` | Six identities for the same actual displacement: full defect under target dilation; both physical comparison arguments scaled by s; the derivative of a genuine source chart in both covariant slots; the entire residual transported with s⁻². | 2511–2514, 2575–2585, 3278–3288; global normalization at 3518–3540. |
| `QuarticCorrection` | Seven theorems for `quarticPosition t A B C D`: its actual derivative, position and velocity bounds, complete strain expansion through degree eight, the same comparison residual, and the complete directional high-order tail bound. | 3103–3108, 3252–3275. |
| `QuarticExponents` | Five numerical theorems: from a ≤ 2⁻¹⁵ and 2β < a/4096 obtain strict margins above 2/5 and 2+1/8, then substitute the actual v = h^(a+2β) in the real powers. | 2599–2605, 3252–3275. |
| `OccupationDivisionChecks` | Three theorems for one complex-linear diagonal inverse: degree-cutoff preservation under the finite nonzero-denominator condition; exact inversion with the full i·m multiplier; actual infinite weighted square-sum estimates with two grades of loss. | 2681–2700, 2740–2777. |
| `OccupationLadderChecks` | Four theorems for the actual square-root coefficients: both number-operator identities, the commutator, degree-cutoff movement, and simultaneous infinite square-sum estimates for creation and annihilation with half a grade of loss. | 2661–2672, 2698–2701. |
| `OccupationPrimitive` | Four theorems for one fixed complex-linear two-row primitive: both equations from the exact compatibility condition; simultaneous-vacuum normalization; coefficient and infinite square-sum bounds without a new input grade; the actual √(2m) derivative factor. | 2701–2708. |
| `NativeDerivativeBounds` | Four theorems for actual `fderivWithin` on one open material buffer: weighted Leibniz bounds, fixed-direction velocity, one Gram pairing, and the full symmetric cross term, at arbitrary finite order k with constants 2^k and 2·2^k. | 2511–2514, 3252–3275. |
| `MaterialVelocity` | Four theorems giving the actual derivative of the physical increment, its directional norm, the difference of centered native velocities, and a conjunction of the velocity bound and whole physical residual for the same quartic position. | 2575–2585, 2607–2609, 3278–3288. |

### Same position, full residual

The quartet is the actual map

```
V = t • A + t² • B + t³ • C + t⁴ • D.
```

The full strain equality includes the remainder

```
t⁵ • (Cross A D + Cross B C)
  + t⁶ • (Cross B D + Gram C)
  + t⁷ • Cross C D + t⁸ • Gram D.
```

`Cross` contains both inner products, so its norm bound includes the factor
two. No mixed term or square of a normal displacement is omitted. The
operator norm is measured after an explicit coordinate-direction map
`ξ : Z →L[ℝ] TangentSpace I x`; the tensor is evaluated on `ξ u, ξ v`.
General-source `tangentSpaceCastModel` is not used as a geometric chart.
The use of this cast in the normed ambient vector space is its canonical
identification with that vector space.

The physical update is `s • F + (s*μ) • V`. Its material residual uses the
same `c`, `mfderiv c` and `s⁻²` on every term. The supplied physical metric
is pulled back independently of the map. The physical normalization is
explicit: scaling the target map scales its Gram by s²; it does not silently
keep an unscaled prescribed metric. The actual installed chart and actual
smoothed comparison are still inputs to these transfer lemmas.

### Infinite sequences and finite cutoffs

The square-sum results use `Summable` and the actual infinite `tsum`. The
spectator index is arbitrary, and the primitive sets all simultaneous active
vacuum coefficients to zero, including nonzero spectator occupations. Its
parent-index map is injective into two copies of the forcing index set; this
avoids a dimension-dependent multiplicity bound.

A degree cutoff for an arbitrary spectator type is not a finite-support
claim. Finiteness of the actual multi-index cutoff must be proved after
specializing to finitely many occupations. The finite divisor branch requires
only its finite degree range to have nonzero eigenvalues. It does not assert
the infinite Diophantine condition on an open angular patch.

## Actual validation and reproducibility

The runtime is Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The unchanged manifest fixes
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All ten package checkouts were
matched to the manifest after the previous temporary checkout was removed
by the environment. Existing runtime and dependency caches were reused.

`validation/continuation-restore-build.log` records successful restoration of
the old proof dependency closure (3195 jobs). The new sources were checked
directly and then built as Lake targets;
`validation/continuation-leaves-lake-build.log` records exit 0, 3201 jobs.
`validation/continuation-bridges-lake-build.log` records exit 0, 3200 jobs,
including the two added physical/finite-grade bridges and the two existing
Mathlib polynomial prerequisites for the next analytic leaf.
The publication-parent build is recorded separately in
`validation/continuation-parent-63c2e913-build.log`; it includes both the
unchanged default entry and the eight owned targets on that synchronized main.
Each new declaration prints only `propext`, `Classical.choice`, `Quot.sound`.
Direct failed elaboration rounds are retained separately or clearly delimited
in their raw logs. Any `sorryAx` in those failed diagnostics is Lean's
temporary error recovery, not a proof accepted in the successful run.

Reproduce the eight leaves from the repository root:

```sh
LEAN_NUM_THREADS=1 lake build \
  CriticalEmbedding.Correction.Phase1.PhysicalTransfer \
  CriticalEmbedding.Correction.Phase1.QuarticCorrection \
  CriticalEmbedding.Correction.Phase1.QuarticExponents \
  CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks \
  CriticalEmbedding.Correction.Phase1.OccupationLadderChecks \
  CriticalEmbedding.Correction.Phase1.OccupationPrimitive \
  CriticalEmbedding.Correction.Phase1.NativeDerivativeBounds \
  CriticalEmbedding.Correction.Phase1.MaterialVelocity
```

For an independent source check of any named file:

```sh
LEAN_NUM_THREADS=1 lake env lean -j 1 -DwarningAsError=true \
  CriticalEmbedding/Correction/Phase1/OccupationPrimitive.lean
```

The package's default `lake build` imports the proposition in
`Foundations/Target.lean`; it does not establish that proposition. A successful
default build must not be reported as a proof of fixed Theorem 1.

## First unclosed inference and active continuation

For Q04, the exact map and full residual algebra are now explicit. The first
unclosed inference is the construction of actual global A, B = Y+P,
C = Z+R, D = U on the installed manifold, from the original independently
prescribed tensor, with the four velocity/placement coefficient bounds and
the low-degree cancellation errors uniformly in the chosen physical charts.
No lemma above takes the desired complete metric estimate as a premise.
Without this producer, the estimates for an arbitrary supplied quartet do
not prove `finite_return` at 2607–2609.

Cross-window source alignment also corrects the owned candidate edge for
Q02.04: SignedPencils' P04.03 provides the actual Gaussian ordinary openings,
while its locally proposed P05.01–P05.02 provides the ambient quadratic and
finite angular sublevel tests. That consumer needs both. The local graph now
has 38 nodes, 86 internal edges and 20 external edges; the root DAG is unchanged.

The finite-order Leibniz bounds on an open material buffer are now proved for
the actual `fderivWithin` of the same positions. Work continues by assembling
the full high-order tail at that grade and connecting it to the physical
transfer. The current joint physical theorem has a pointwise first-velocity
bound and the full tensor identity; it does not yet assert the final C^k
metric-error bound. For a closed output buffer, derivatives are computed on its open
neighborhood before restricting to the output set.

For Q01, the remaining first analytic identification is the Hermite transform
from physical Schwartz functions with chirped Gaussian multiplier to the
occupation coefficient space, including completeness and seminorm bounds.
The new sequence operators are concrete and bounded on their stated grades;
they do not supply that transform, its unitary coordinate changes, or the
actual two-row geometric representation. The same finite polynomial branch
continues independently of this completion.

The required global theorem remains unproved. Its absolute threshold before
M and g, all closed manifolds including empty/disconnected/nonorientable
ones, one smooth embedding, independent metric, and exact n(n+1)/2 target
dimension are unchanged. This is a continuing proof checkpoint, not a
completion claim or a promise of work after the current run ends.
