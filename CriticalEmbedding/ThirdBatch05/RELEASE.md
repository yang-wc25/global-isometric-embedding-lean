# Marked-root and single-sphere packet: 20 verified declarations

The current packet contains fifteen theorems, four definitions and one
abbreviation. The two additional theorems are the registered K3 producer and
its K2 identity-parameter instance. Both retain their frozen public heads.

| New module | Actual result and boundary |
| --- | --- |
| ParametrizedRootExceptions (K3) | The preimage of the double-root-or-singular-root parameter set is closed under a continuous map from an arbitrary topological parameter space. The single ambient equation need only be C1 at the points on that map's image and the compact mark subset. Only the mark model is finite dimensional. |
| CompactDifferentialRootExceptions (K2) | The same exceptional parameter set is closed, by applying K3 to the identity map. This adds no second proof producer. Compact marks may be empty or have boundary. |

The actual ThirdBatch01 C1 dependency is the published
`ParametricRootSeparation.lean` blob
`3947d5d401d1d04e8c8f9e4a543e4fadcf697b52`. It was freshly recompiled as
an upstream input; this release does not modify its owner's path.

## Current verification

The `fresh20-04` attempt used the pinned compiler and unchanged manifest,
the original shared lock, a new empty compilation prefix, and a read-only
mount of the shared donor cache. All twelve strict commands
(`lean -j 1 -DwarningAsError=true`) exited 0. The four explicit Lake targets
All, Checks, K2Checks and K3Checks passed together with
`lake --no-cache --wfail build` (2507 jobs, exit 0). All fifteen frozen source
and configuration inputs stayed byte-identical.

The aggregate reader actually printed all twenty axiom closures, each exactly
`[propext, Classical.choice, Quot.sound]`, and ten complete types. Each
dedicated K2/K3 reader printed its complete type and axiom list separately.
The independent original audit role checked the raw logs, frozen heads,
sources, compiled object hashes and all command receipts. It did not run a
second concurrent compiler.

[Full actual records](verification/fresh20-04/records.json) retain all 47
text files with exact identities, including the runner, frozen sources,
environment, stdout/stderr, individual receipts, summary and actual tool
execution transcript. [Independent review](verification/fresh20-04/independent-audit.json)
records the separate source and evidence checks.

The earlier `fresh20-01` K3 style failure, `fresh20-02` unknown final outcome,
and `fresh20-03` missing-import failure remain distinct historical records.
The [cache evidence index](verification/recovery-cache-evidence-index.json)
preserves the failed first repair, successful bounded retry, complete
compressed inventories and independent data rehash. Cache restoration itself
is not counted as a proof.

The default root and its configuration remain unchanged. Its prior actual
default build is retained in the earlier release record below; no new default
build is claimed for this attempt. The prescribed-metric Theorem 1 remains
open, and the default root still only defines its target proposition.
K4, Q1, I1, I2, T1, Z1 and Z1T require their own remaining native gates.
[Geometric handoff](GEOMETRIC_HANDOFF.md) records the route to the original
Stress owner's actual incidence/projection obligations.

## Retained earlier release record

The following eighteen-declaration record describes the earlier publication
at `eec8e0561ac6299fbdd98d447f60ca8b032091f7`. Its statement that K2 is a
subsequent unreleased candidate is historical; the verified extension above
supersedes that status.

### Earlier packet: 18 verified declarations

The five production modules below contain thirteen theorems, four definitions
and one abbreviation. They passed strict native Lean checks, the explicit
owned-module Lake build, actual axiom queries, and a fresh-prefix recompilation.
U1 was already released separately at `7793831c64ea1a9e96f47eb5c00ccff357395841`;
the other seventeen declarations form the continuation in this packet.

The prescribed-metric Theorem 1 is still open. The repository's default root
defines `PrescribedMetricTarget`; no proof of that proposition is present in
this packet. The original Stress owner retains the actual geometric incidence,
exceptional-set covers, normal bundles, local coefficients and Thom comparison.

## Results and exact boundaries

| Module | Public declarations | Result |
| --- | ---: | --- |
| UniformMarkSeparation | 1 theorem | A positive lower bound on the mark part of a joint strict derivative gives a uniform μ/2 chord lower bound for two marks at the same nearby parameter. Arbitrary real normed spaces are allowed. |
| CompactRootExceptions | 1 theorem | With compact marks, closed root and singular relations and common-rectangle uniqueness away from singular roots imply that parameters with a singular root or two distinct roots form a closed set. No Hausdorff or nonempty hypothesis is added. |
| EquatorialRetraction | 1 definition, 8 theorems | The actual-radius nonpolar sphere formula preserves norm and nonpolarity on the unit time interval, scales height, fixes the equator, has the stated endpoints, is invariant under axis reversal, and is jointly continuous at nonpolar coefficients. |
| EquatorialHomotopy | 1 abbreviation, 3 definitions, 2 theorems | The same formula gives a continuous equator projection, a retraction identity and a Mathlib relative homotopy from inclusion after projection to the identity, with an explicit pointwise formula. Any real radius is allowed. |
| EquatorialNaturality | 1 theorem | The total formula commutes with an arbitrary real linear isometry, without requiring surjectivity, a unit axis, nonpolarity, or a time-interval condition. |

The single-sphere homotopy belongs to the nonpolar incidence before deleting
the bad set. It can lower matrix rank and does not itself define a homotopy on
the rank-at-least-three good locus. `INTEGRATION_REVIEW.md` records this order of
use, the compact-mark closure obligations and the source's degree counts.
`REUSE.md` identifies the existing proper-projection and closed-embedding APIs;
no duplicate general topological theorem was introduced.

## Native verification

All runs used the pinned Lean 4.35.0 compiler `eb6cafb`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and the unchanged dependency manifest.
The existing shared lock had device 65040 and inode 934756. Exact commands,
real exit statuses, source hashes and complete stdout/stderr are retained in
the corresponding verification directories.

| Gate | Actual result | Record |
| --- | --- | --- |
| U1 and K1 producer strict checks | exit 0 | `verification/first-06/` |
| Current E1, E1H, E1N, All and Checks strict checks | five exits 0; production diagnostics empty | `verification/packet-05/` |
| `lake --wfail build +CriticalEmbedding.ThirdBatch05.All +CriticalEmbedding.ThirdBatch05.Checks` | exit 0, 2114 jobs | `verification/packet-05/lake-owned.json` |
| Actual 18-name reader | each closure exactly `propext`, `Classical.choice`, `Quot.sound` | `verification/packet-05/Checks.log` |
| Unchanged default `lake build` | exit 0, 2608 jobs | `verification/u1-release-01/lake-default.json` |
| Fresh-prefix producer/entry/root chain | nine exits 0 | `verification/independent-18-01/summary.json` |

The default result is reused because its actual root and configuration inputs
did not change. It retains the seven pre-existing module-import warnings in
the unchanged globalEmbedding/Target sources. The owned library gate used
`--wfail` and passed. A default root build does not certify every unimported
historical module or prove the prescribed-metric target.

The fresh chain excludes the author's repository output directory from
`LEAN_PATH`. It first recreates all five production modules in a new empty
prefix, then recreates All and Checks there, and finally compiles the unchanged
Target and root entry. The fresh 18-name reader has 8724 bytes and SHA-256
`d7e6db3bc0159adfb8fdf9c5bf9ee1464199eb00aa14d60cf4512d3110495c6c`,
identical to the author's complete reader output. The independent reviewer
checked the actual environment, each of the nine receipts and output hashes,
the exact declaration list and all eighteen axiom closures. The native commands
were executed by the lead; this is separate source and receipt review plus a
genuinely separate compilation prefix, not a claim that the reviewer ran a
second concurrent compiler.

## Failure history and subsequent work

The retained attempts distinguish waits from Lean failures. The first five
lock attempts started no compiler. The first E1 strict attempt rejected
redundant tactics and simplification arguments. E1H's first two attempts
rejected an incorrectly inferred argument to `ContinuousAt.comp`; the repair
specified the function and point explicitly. The first combined Lake gate
rejected legacy-module import warnings. After modernizing the headers, a
definition-equality export check identified an unexposed reduction. The final
version exposes the intended public formula/predicate and proves the same
pointwise theorem with a kernel-checked proof. No warning option was disabled,
no statement was weakened, and all earlier failures remain separate from the
successful final receipts.

`CompactDifferentialRootExceptions.lean` is a subsequent K2 candidate, outside
this 18-declaration packet. Its registered final statement composes the actual
ThirdBatch01 C1 producer with K1. Local work may inspect that owner's already
verified immutable candidate, but K2 is not counted or released before its
real dependency is on main and K2's own native gates succeed. No additional
axiom or duplicate finite-dimensional bridge is used to fill that dependency.

This is a continuation of the existing DAG and the same three direct agents.
It does not close Theorem 1 or end the remaining formalization work.
