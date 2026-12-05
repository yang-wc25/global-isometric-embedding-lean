# Joint import of the published CompactParametrix sources

The proposed observer imports all 35 Lean files in eight B03 source packets through commit `6045657af4aab039070d9a3a529b09b1295f27f3`. The packet manifests, source readbacks and current file bytes agree on all 35 SHA-256 hashes and Git blobs. The proposed `PublishedChecks.lean` path was absent when the scope was recorded at 2026-12-05T21:35:51.873603+00:00. Joint compilation is pending. [Frozen scope](PUBLISHED_IMPORT_SCOPE.json)

## What the observer tests

B01 documented two separately checked imports that generated the same top-level instance name in one environment. Its joint import failed before the consuming theorem could elaborate. The proposed B03 file exercises exactly this class of integration failure by loading every published producer and consumer together. Its only commands are 35 explicit imports and 71 fully qualified `#print axioms` queries. It introduces zero declarations, instances or new mathematical proof nodes. [B01 joint-import failure](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445566567)

## Lean module format

Of the 35 inputs, 28 use the `module` header and 7 use ordinary Lean imports. The observer uses ordinary imports, with one explicit line per frozen path. Lean 4.35.0 checks every direct import of a `module` file and rejects a dependency whose header lacks `module`. For an ordinary root, the loader imports the transitive dependencies and disregards their module-system annotations. B03 previously observed this check directly when a module-format parity source imported the ordinary P02 parity sum. [Lean 4.35.0 loader](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Environment.lean#L2116-L2125) · [Parity import diagnostic](Logs/ExteriorParity-hilbert_post15.log)

## Frozen inputs

| Packet | Lean files | Source commit | Evidence |
| --- | ---: | --- | --- |
| Initial analytic and projected-map packet | 7 | `719f2457637a27fa6349e88506932c879bfba1e3` | [Verification](VERIFICATION.json) · [Readback](READBACK_PACKET1.json) |
| CP13 | 3 | `541e91e33af26eacbdcdc49251db6d27b56ef945` | [Verification](CHARACTER_VERIFICATION.json) · [Readback](READBACK_CHARACTER.json) |
| CP14, CP15 | 6 | `551883148319e1b8760d36deb85f3b2c50b9b72f` | [Verification](HILBERT_VERIFICATION.json) · [Readback](READBACK_HILBERT.json) |
| CP14e, CP16, CP17 | 6 | `221eb7596850b2416b6cf672b6581335b1846b23` | [Verification](DEGREE_VERIFICATION.json) · [Readback](READBACK_DEGREE.json) |
| CP18, CP19 | 5 | `7c9e53c85b32a9cd14019ade16807e8ee0967d7a` | [Verification](PARITY_VERIFICATION.json) · [Readback](READBACK_PARITY.json) |
| CP20 | 2 | `fe3b1384bb3308e73c09a433e51007c3d9841a4a` | [Verification](HARMONIC_VERIFICATION.json) · [Readback](READBACK_ENERGY.json) |
| CP21, CP22 | 4 | `8b64fcae5097893c918758075c4a1e99a55d1535` | [Verification](LP_GRADING_VERIFICATION.json) · [Readback](READBACK_LP_GRADING.json) |
| CP23 | 2 | `6045657af4aab039070d9a3a529b09b1295f27f3` | [Verification](LP_PULLBACK_VERIFICATION.json) · [Readback](READBACK_LP_PULLBACK.json) |

The 21 producers declare 52 theorems, 15 definitions and four abbreviations. The 14 consumers collectively query precisely these 71 names once each. The scope records the producer and existing consumer of every name and the provenance of every path. The SHA-256 of the sorted fully qualified names, with one final LF per line, is `654c333bf39a32ff9f18327a1cb19ce21829f07df47115cfeb9ed33e73a4911e`. The exact scope file has SHA-256 `88072774d3fe4c4594ed15716d10db4532513b26644d6cf43b627f4ed04acd75`. [Machine-readable scope](PUBLISHED_IMPORT_SCOPE.json)

The original scope contraction left seven exploratory files outside the published inputs. They are `Checks.lean`, `Eigenspace.lean`, `EquivariantParametrix.lean`, `Fredholm.lean`, `Invariant.lean`, `Perturbation.lean` and `Reverse.lean`. The inventory follows the source-publication receipts. [Scope contraction](PUBLICATION_SCOPE.md)

## Validation sequence

1. Before authoring the observer, record the scoped claim and verify the 35 source hashes against the eight immutable readbacks.
2. Import all 35 paths in the manifest order into one ordinary file. Emit each frozen fully qualified axiom query exactly once in name order.
3. Build the selected Lake target. In a fresh direct Lean process, load the observer and evaluate all 71 native axiom queries with the default warning policy and all configured linters enabled. Preserve the ordinary-to-module format warnings in the raw output. Compare each name and axiom set with the packet evidence, including empty axiom sets. Record both commands, actual warnings, exits and source hashes. This validation step refines the initial planning snapshot with SHA-256 `93f6a6ddaaae5b9744eb0ab7acbceaeefd2a08553b52b7ad1caa0d7765e3e0f5` before claim registration and source creation.
4. Record the result as a joint-import observation. The public embedding statement still requires its unconditional proof.
