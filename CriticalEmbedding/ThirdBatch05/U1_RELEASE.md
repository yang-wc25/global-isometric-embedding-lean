# U1: uniform separation for marks at a common parameter

This release contains one proved mathematical declaration and its dedicated
reader. It makes the already agreed U1 producer available to ThirdBatch01's
`exists_uniform_vertical_chord_lower` without waiting for the separate equator
packet. The prescribed-metric theorem remains open.

## Exact interface and scope

`CriticalEmbedding.ThirdBatch05.exists_uniform_mark_chord_lower_of_bound`
has arbitrary real normed parameter, mark and target spaces P, E, F. If
`f : P × E → F` has strict derivative D at `(p₀,z₀)` and a specified μ > 0
satisfies `μ * ‖v‖ ≤ ‖D (0,v)‖` for every mark direction, it returns common
neighborhoods U of p₀ and V of z₀ such that

    μ / 2 * ‖z - z'‖ ≤ ‖f (p,z) - f (p,z')‖

for every p ∈ U and every z,z' ∈ V. The same parameter occurs on both sides
of the difference. There is no finite-dimensional or completeness premise.
The bound follows from Mathlib's two-point strict-derivative approximation on
a neighborhood and the cancellation of the common parameter direction.

The source is `UniformMarkSeparation.lean`, SHA-256
`35e646adcea0fae6ea714948d827be9053dbb6cff9763589f75f853bbced656e`,
Git blob `cce69086805b2272fc2b5551a08025aea4907535`. Its bytes have not changed
since the first successful native proof check.

This is the local analytic input to the fixed manuscript's line 1513, commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. ThirdBatch01 owns the C¹ and
finite-dimensional injectivity bridge and the filter collision consumer.
The actual moving-bundle relations, exceptional-set image covers and global
prescribed-metric endpoint remain with their original owners.

## Actual native evidence

The lead executed these commands under the existing shared lock, device 65040,
inode 934756. The original JSON records contain the full commands, paths,
source identities, elapsed times, output hashes and real exit statuses.

| Gate | Result | Evidence |
| --- | --- | --- |
| Producer `lake env lean -j 1 -DwarningAsError=true` | exit 0, 7.990 seconds | `verification/first-06/UniformMarkSeparation.json` |
| Dedicated reader with the same strict flags | exit 0, 8.791 seconds | `verification/u1-release-01/U1OnlyChecks.json` |
| `lake --wfail build +CriticalEmbedding.ThirdBatch05.UniformMarkSeparation +CriticalEmbedding.ThirdBatch05.U1OnlyChecks` | exit 0, 1986 jobs, 4.728 seconds | `verification/u1-release-01/lake-u1.json` |
| Unchanged default `lake build` | exit 0, 2608 jobs, 10.911 seconds | `verification/u1-release-01/lake-default.json` |

The dedicated reader actually prints this declaration's axiom closure:
`[propext, Classical.choice, Quot.sound]`. It also displays the full
universe-explicit type. Its raw output is preserved without filtering in
`verification/u1-release-01/U1OnlyChecks.log` (SHA-256
`7d0c5bb68f7ae9fd1587403c4596392c11c482bf033c08cbc44b8fc8c8d5dc63`).
The independent reviewer matched the declaration, exact source hashes, reader
output and all three release-process receipts. No custom axiom or proof hole
is present in this producer or its dependency closure.

The default build elaborates the unchanged `Foundations.Target` proposition
definition. It is not a proof of Theorem 1. Its existing import-system warnings
are retained in the raw log; the explicit owned-module build used `--wfail`
and succeeded. The materialized workspace contains the relevant import closure,
not a claim that every historical source file in the whole repository was built.
The receipt's wider source-hash observations include other unchanged local
candidates; those observations do not claim their compilation or publication.

The original proof role additionally inspected ThirdBatch01's six successful
`first-packet-05` commands in its shared workspace. That downstream candidate
uses the identical U1 bytes and directly calls U1. This is independent
integration evidence, not a claim that ThirdBatch01's candidate was already
on main when this release was prepared. Its subsequent publication belongs
to that window.

## Dependencies and continuation

Lean remains 4.35.0 / compiler `eb6cafb`; Mathlib remains
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and the existing globalEmbedding
dependency remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
The ten actual package heads and the runtime binary hashes were independently
rechecked in `verification/pre-release-environment.json`.

The K1/equator packet continues through its separate Lake and fresh-prefix
checks. Its historical strict successes and later import/export repairs are
not merged into this one-declaration release result. K2 remains a consumer of
the actual ThirdBatch01 producer, with no duplicate bridge or stand-in axiom.
