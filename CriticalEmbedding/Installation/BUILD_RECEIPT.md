# Installation phase-one build receipt

## Published source and scope

The source packet was published as
[ad2fb41de8064a1d616b522da573d1b0b495a679](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/ad2fb41de8064a1d616b522da573d1b0b495a679),
with parent `be6b16f83b173e95ffd2b25a2a9f6f7817352429`. The ref update used
that exact expected SHA and `force=false`; an immediate independent read
observed the published commit at main. All 24 changed files are inside
`CriticalEmbedding/Installation/`.

Every published file was fetched again at the immutable source commit.
Complete UTF-8 contents and Git blob SHA matched for 24/24 files. See
[the per-file readback receipt](logs/published-readback.json).
Earlier main movements were synchronized before retrying. One earlier ref
update returned a GraphQL error; its proposed commit was not observed at main
and is not counted as a publication.

## Actual postpublication checks

The toolchain is Lean 4.35.0, compiler revision
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is pinned at
`56a005855ea17e0b0958f73ec801ae140b0a1679`; the existing export dependency is
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
The main manifest blob is
`a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

The repository's Lake file and manifest were unchanged. The existing local
package checkouts were verified against every manifest revision, then passed
through Lake's `--packages` option. The host-specific override inventory is
preserved in [runtime-package-overrides.json](logs/runtime-package-overrides.json).
All compiler work was serial, with `LEAN_NUM_THREADS=1` and `lean -j1`.
The full commands, durations, exit statuses and outputs are in
[postpublish-checks.json](logs/postpublish-checks.json) and
[postpublish-checks.log](logs/postpublish-checks.log).

| Check | Observed result |
|---|---|
| Root `lake --packages=… --no-cache build --fail-fast` | Exit 0; 2608 jobs |
| `Candidates.lean` | Exit 0 |
| `AlgebraAudit.lean` | Exit 0 |
| `MetricAudit.lean` | Exit 0 |
| `IdentityAudit.lean` | Exit 0 |
| `Bridges.lean` | Exit 0 |
| `Checks.lean` | Exit 0 |
| Source scan of these six files | No proof placeholders or custom axioms found |
| Nine public audit declarations, `#print axioms` | Only `propext`, `Classical.choice`, `Quot.sound` |

The nine declarations are four coefficient identities, four finite-sum and
residual identities (including `stageSum_mul_left`), and the divided terminal
residual identity. Their exact names and source blob hashes appear in the
compiler output and JSON receipt. The `Checks` file also checks their real
instances and the proposed metric/native-position interfaces.

This is a scoped success. The root currently imports the target proposition;
it does not import the whole phase-one audit corpus and does not prove
Theorem 1. The six explicit file compilations are therefore reported
separately. The geometric applications must still identify these coefficients
with the derivatives and Gram tensors of one actual map. H6/H7, the uniform
comparison neighborhood, the installed signed windows, the installation
theorem and Theorem 1 remain unproved.

The shared DAG still has `frozen=false`. This packet is submitted for
coordinator review under the user's two-stage rule. There is no custom axiom,
extra global frame, connectedness, orientation or local-to-global assumption
added to the endpoint.

## Preserved unsuccessful attempt

The initial invocation before synchronizing the remote manifest entered
duplicate dependency/update work and was deliberately interrupted. Its actual
exit status was 130. The raw log is retained as
[lake-build-initial.log](logs/lake-build-initial.log); subsequent successful
builds are separate records and do not relabel that attempt as a success.

