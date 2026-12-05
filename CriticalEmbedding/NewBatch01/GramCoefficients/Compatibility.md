# A real joint-import defect and its minimal repair

The first AH25 source compilation failed while importing both the native
cometric and the reference-family estimate. It could not merge the two
already compiled environments. `QuadraticUnitSphere` and `FiniteReadings`
each exported the anonymous top-level local-instance declaration named
`CriticalEmbedding.NewBatch01.instInvertibleRealOfNat_criticalEmbedding_1`.
Both had imported `FiniteJet`, which supplied the earlier unsuffixed name.
The actual diagnostic and source snapshot are retained in the AH25 first
author attempt; an independent static inspection confirmed the three sites.

The old AH21 and AH23 source and single-entry aggregate successes are real
results for their recorded inputs. They do not verify this combined entry.
This is a module integration defect, not a mathematical counterexample or
an additional axiom. The published AH21 source was
`7a20afdb885c99bfc0e6bd51f43caf68d8eee141b1b0b30bcbf68aa6aa7c0fd6`.

The repair removes only AH21's top-level anonymous instance and introduces
the same `Invertible (2 : ℝ)` instance by an anonymous local `let` inside
its sole theorem proof. The entire public theorem header is byte-for-byte
unchanged. The successful source SHA256 is
`5f2c0c1e0b2978cd7447adc49f4c73578e72c467019cafac7ae6371f06d3eeb8`,
Git blob `0485b268a6d46205f3b0310fdb84311d46b9060a`. The original owners'
sources are untouched, and the earlier source/object evidence is preserved.

Author attempt 06 used `letI`. Its actual strict source command exited 1
because the style check requires `let` rather than `letI` inside a proof.
That failed input has SHA256
`adca7e299a04857abce1b031a4fedad9fc05b80fbe655d3696da388fd0493c9d`
and its retained receipt has SHA256
`80e0850e470b0e6b256178a2d2f76b1fb87da3ae995007a0d27ca1ca7da4c270`.
The style check was not disabled. Attempt 07 made the prescribed change;
the source then exited 0 in 2.91915 seconds, and the exact joint-import
query exited 0 in 1.98870 seconds. The latter keeps FiniteReadings first
and QuadraticUnitSphere second, the same direction as the actual failure.
Its exact native declaration has only the standard three axioms. Receipt
07 has SHA256
`6be9ff50414776b774076978ed885b95da70999b7f5559ee73ac6f6e6810cecd`;
its actual new object has SHA256
`f9970d010cfb75428c00cddc05530b5903445992f25ac368c05f3c063cca989f`.

The verification dependency graph is now explicit:

1. Recompile the repaired AH21 from the published FiniteJet closure.
2. Import that new object and then the existing QuadraticUnitSphere in the
   same order that triggered the failure, and query the exact theorem.
3. Independently repeat that source/combined-entry verification in a fresh
   object directory, with actual producer hashes.
4. Rebuild the unchanged native-cometric source against the new AH21 object
   before attempting the actual AH25 consumer again.
5. Re-run the canonical AH21 All/Checks build, default build and fresh strict
   native query. `Checks.lean` now permanently imports QuadraticUnitSphere
   after the AH21 aggregate so this public entry detects a recurrence.

All five steps now have actual successful receipts. The independent
combined receipt is `2bb4e6d872cb66894b2c7c5d4fc9b1566dd34e3ee08e66e28f128e15fe559c73`;
the canonical repaired-entry receipt is
`4a1cc5e6919e0dabb81012566529ff27bbb2e73af66eadda4e70a1908233a377`.
Author 03 recompiled the unchanged native-cometric source against the new
AH21 object, and AH25 author 02 then compiled the unchanged actual combined
consumer. Its original failed source and successful source are byte-identical.
The deep AH25 source header was compared byte-for-byte to its pre-code graph;
the default printed query abbreviates some nested terms. See BUILD.md for
all actual timings, scope limits and evidence hashes.
No published verification log is overwritten or relabelled. The public
embedding target is still a proposition definition, not a proved theorem.
