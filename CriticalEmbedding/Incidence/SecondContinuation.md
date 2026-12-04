# Incidence: second continuation proof checkpoint

This builds on `df343ac9b44a6fa1f4fa945135abcc748b3e87dc`, without changing the
public entry point, common interfaces, Lake configuration or public DAG. The
first checkpoint was read back in full (53 files, exact contents and Git blobs)
and its 17 Lean source files were then individually recompiled. Its root build,
standalone build, per-file recompilation and 89 actual theorem axiom lists all
passed. The complete postpublication receipt is retained in
`logs/continuation-postpublish-df343ac.json`, SHA256
`84a3907b2a4029abca954f465652494b49350d6b4979be8ac0b70a45ed6b6306`.

Before this second checkpoint, actual main was first synchronized to
`3499352791667c1fe3aef900ef5942da694365e3` (118 changed blobs) and then to
`490bbbf03622de3e7bd4edfe4cecd211e318dada` (192 further changed blobs).
Every changed remote file was fetched at its exact commit and verified against
its Git blob. No unpublished Incidence proof was overwritten. The earlier
expected-SHA publication attempt returned a GitHub server error and was not
reported as a publication. Root build, standalone build and the 146-list
axiom check were repeated successfully on the latter actual main; the raw
receipt is `logs/second-synced-490bbbf-build.log`.

## New proof bodies

| Module | Actual proved statement | Fixed manuscript location |
|---|---|---|
| `JointJetFamily` | The same finite parameter family is jointly smooth in parameter and material point. Its entire first-jet table is jointly smooth in actual tangent-bundle coordinates. The parameter-to-first-jet map is an explicit continuous linear map; its real Fréchet derivative is surjective at every initial parameter and every material point. | 388–390, 456–462, 636–641 |
| `GoodCopyDerivative` | A donor strength constant on the good open region has zero actual `mvfderiv` on the whole closed support of every piece. The piece times that strength differential is zero everywhere, including support boundaries. | 705–713 |
| `NestedSelectors` | From the same smooth site functions, simultaneously construct larger nonnegative smooth selectors. Each selector is one on an **open neighborhood of the entire closed site support**; its closed support stays in the original buffer and remains disjoint from every other selector of the same color. Empty sites produce zero selectors. | 711–719 |
| `SiteCost` | For the already selected functions, every active closed-support pattern has a witness in the original cores. Hence every later monotone cost bound on those cores persists throughout the material space, with no loss depending on the number of colors. The loss-locus version treats the empty inventory outside the locus. | 688–704 |
| `OldGraphSparsity` | For the actual `u ⊙ v` on a simple graph, exact equivalence with the external common-neighbor and internal nonedge opposite-ratio conditions. A nonzero coordinate of `u` makes its closed star determine the full partner, giving the exact degree-plus-one dimension bound. | 368, 385 |
| `OldRowSynthesis` | Named point, shifted-edge and isolate rows have a unique coefficient inverse. Their image is exactly the common zero set of the actual line readings. The literal finite row span and `Fintype.linearCombination` map are proved, and the same rectangular P gives the exact material congruence formula. Optional line squares supply the remaining diagonals. | 352–358 |
| `ActualMasterRows` | The same actual D, pulse, scale, amplitudes, code and public blocks give the exact master-row combination identity. Reweighting by `w_i=D_i t_i` cancels the same D in the detector. Baseline detection plus the separately stated actual-output exclusion yields injectivity of this same row table. | 579–593, 725–782 |
| `MeasuringCoupling` | Build an actual finite operator from the selected colors, targets, five-row slot weights and selectors. Reuse the existing inverse theorem on the compact image of the **same** global operator/baseline pair. Obtain one positive radius and one inverse solution table for the entire compact manifold, every site and every five-row block. Differentiate the equation on the actual open support plateau to derive the H4 firsts with `v=dΦ_target`. | 783–799 |

All eight modules contain real proofs. They are not additional unproved fields
on a structure asserting the desired geometric construction. In particular,
the `MeasuringLayout` contains only the finite color, target and slot maps. Its
operator, matrix, common inverse radius and first-derivative equations are
constructed by theorems.

## Reuse and boundary conditions

`MeasuringCoupling` imports the actual published
`CriticalEmbedding.Coefficients.Continuation.SmallCouplingInverse` from
`0577312e4abd5a7891a4d02c24dfb2584d6b885b`. It does not re-prove the general
inverse theorem or modify the Coefficients source. A compact material space
is mapped into the normed space of `(L,b)` pairs, so the inverse is constructed
on one compact image without a global frame or material metric. The chosen
positive measuring coupling must still come **after** the final finite list
of strict windows and derivative grades. A radius of invertibility alone is
not a proof that all those later windows persist.

The rewrite and selector theorems control `tsupport`, not only nonzero values.
They impose no regularity on the zero set of a smooth cutoff. Empty materials,
empty site indices and coinciding target names remain allowed. The common
measuring solution also permits feedback: a receiving name can itself be a
measured row. An actual audit example solves the scalar feedback equation
`p = b + p/2` and obtains `p = 2b` from the same inverse equation.

The new `ActualMasterRows` conclusion is a consumer of two clearly named
inputs: `hdetect` and `houtputs`. The formal public/private block argument
that forces the actual two outputs to vanish is not asserted by this file,
nor is the existence of the detector vectors. The exact same D occurs in
the row combination, reweighted baseline relation and detector denominator;
the pulse coefficient is never replaced by one.

## Audit and the still-open producer chain

The frozen `StandaloneAudit.lean` for this checkpoint has 22 direct proof
modules: **129 public theorem constants and 17 private helper theorems**.
The actual final audit prints 146 axiom lists. Five pulse-allocation proofs
use only `propext` and `Quot.sound`; the other 141 use only
`propext`, `Classical.choice` and `Quot.sound`. Six boundary examples also
compile. `logs/standalone-audit-second.log` preserves the raw independent
output, including an isolated recompilation of `MeasuringCoupling` before
the final import check. Its SHA256 is
`ef7ff93edd3b549039f3827fd3baa28ccc769e636d9a598bf2ad5646d566a78d`.

The first unclosed geometric producer remains the fixed-plane sparse and
union-of-support loss-two generic election at **TeX 361–365**. The actual
joint finite jet family now supplies its joint regularity and parameter
surjectivity inputs. The rank-stratum codimension/projection step and one
common chosen scalar tuple for the whole pretested layout library remain.
The preferred support chain still needs the actual eligible colored cores
from the host dimension argument at **TeX 668–677**, as described in the
first continuation. The OldGraphSparsity and OldRowSynthesis proofs do not
yet constitute the exhaustive flagged old-graph classification.

To replay the current proved import closure, with the fixed Lean 4.35.0 and
unchanged dependencies on PATH:

```bash
lake build
lake build CriticalEmbedding.Incidence.StandaloneAudit
lake env lean -j1 CriticalEmbedding/Incidence/StandaloneAudit.lean
python CriticalEmbedding/Incidence/verify_continuation.py --label replay-second
```

The root target remains a statement of the global theorem, not a theorem
proof. The unconditional prescribed-metric Theorem 1 and its full dependency
closure have not yet met the release gate. Work continues in the same owned
path on actual critical-site buffers, old flag cases, baseline null charts,
the coupled payment identity and the formal block-rank contradiction.
