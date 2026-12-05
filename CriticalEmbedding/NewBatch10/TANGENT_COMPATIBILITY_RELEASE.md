# T7g: the tangent restriction of the same whole-bundle witness

This packet adds five public theorems in `TangentStableCompatibility.lean`.
It consumes the full bundle construction published in
`a2126358e256146e65a78694361cb055e4707511` and preserves the original
`e,a,b,c,d` throughout. It does not choose a second independent coordinate
trivialization and then identify unrelated witnesses.

## Exact conclusions

| Declaration | Conclusion for the fixed witnesses |
| --- | --- |
| `tangentAnalysis_eq_cancelledStable_comp_inl` | The analyzed tangent linear map equals the cancelled whole-fiber equivalence composed with the original tangent inclusion. |
| `cancelledStable_symm_tangentAnalysis` | The inverse of that same whole-fiber equivalence sends `G x v` to `(v,0)`. |
| `mem_tangentAnalysis_range_iff_aux_eq_zero` | A vector belongs to the tangent image exactly when its auxiliary component under the original inverse `e⁻¹(S y)` is zero. |
| `stableTrivialization_tangent_apply` | The given total-space diffeomorphism sends `(x,(v,0))` to `(x,G x v)`, including equality of the base point. |
| `exists_critical_stable_trivialization_with_tangent_restriction` | For the original full smooth stable input and `2 ≤ n`, one choice gives the whole diffeomorphism, its smooth injective tangent restriction, the image test and both full forward/inverse formulas. |

The algebraic fiber statements require no topology or norm on the auxiliary
fibers. The total-space evaluation lemma uses the order-one manifold instance
needed to construct the actual tangent bundle. The existence theorem uses the
same compact smooth manifold and genuine auxiliary vector bundle as T7f;
smoothness supplies that order-one instance. No assumption of nonemptiness,
connectedness, orientability, parallelizability or preservation of the original
prescribed metric was added.

## Compiler evidence

Source Git blob: `bc88967bd870a6dae05c57a54e0a2eaf85d99c9f`.
Source SHA-256: `d346dbb1440a5ce88f2c722e9cec3b7367815b6f00b151d03c7b6795edb2f478`.
Size: 8422 bytes. Toolchain and dependency pins are unchanged.

The one finite serial batch queued at 18:23:56 UTC and acquired the shared
compiler lock at 18:28:09 UTC on 2026-12-05. These are the actual completed
commands, not estimates:

| Command | Result |
| --- | --- |
| `lake env lean -j 1 -DwarningAsError=true -o .lake/build/lib/lean/CriticalEmbedding/NewBatch10/TangentStableCompatibility.olean CriticalEmbedding/NewBatch10/TangentStableCompatibility.lean` | Exit 0, 18:28:09–18:28:27 UTC. Exactly five axiom reports. |
| `lake build CriticalEmbedding.NewBatch10.TangentStableCompatibility CriticalEmbedding` | Exit 0, 18:28:27–18:28:41 UTC. `Build completed successfully (3218 jobs).` |

All five axiom lists are exactly `[propext, Classical.choice, Quot.sound]`.
The source declarations, source queries, expected-name list and raw output agree
as sets of five distinct names. The runner recorded unchanged Git and SHA-256
hashes for all 29 project sources and three configuration inputs. Independent
review recomputed those hashes and the import closure. The other 28 project
sources and three configuration files match the immutable published tree at
`551883148319e1b8760d36deb85f3b2c50b9b72f`.

Evidence: `verification/restriction-2026-12-05/round-3/receipt.json`,
`restriction-strict.log`, `lake-build.log`, and
`verification/restriction-published-dependencies.json`. `verify_restriction.py`
reproduces the two-command batch using the same shared lock. Lake's legacy
dependency/module warnings are retained in the raw log; the strict direct
source check exited zero.

## Failed rounds and publication scope

Round 1 failed on notation projection elaboration and a missing tangent-bundle
manifold instance. Round 2 failed on a dimension parameter captured by local
notation and expensive definitional-equality elaboration. Subsequent unknown
names and `sorryAx` in those failed logs are Lean error recovery, not verified
proofs. Round 3 removes all four local notations and uses existing proved
forward/inverse formulas. No checking option was weakened.

The core `All.lean` and `Checks.lean`, and the 24-query `ExtensionChecks.lean`,
keep their historical scopes. This packet adds five distinct theorems to the
previously verified 46 core declarations/checks and 24 extension declarations.
The raw receipts, rather than a cumulative count, identify what was checked.

Publishing uses latest main with its exact `expected_sha`, `force=false`, and
only `CriticalEmbedding/NewBatch10/`. The previous whole-bundle publication's
29-file readback receipt is archived here. The present commit's readback will
be recorded after the immutable commit exists.

Original Reference still owes the stable input for every closed manifold.
B02 retains the immersion/seed consumers. The full correction on the original
metric, absolute threshold and unconditional main theorem remain open. This
publication is a continuation checkpoint.
