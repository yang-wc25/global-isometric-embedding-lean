# Fourth group: physical compatibility and one plane election

The five-source group is PhysicalCompatibilityChart, PhysicalCompatibilityForms,
PhysicalLeftRestriction, PhysicalPlaneElection and PhysicalElectionChecks.
It contains nine definitions and eleven theorems, including one independent
concrete check. Every public declaration is printed by full name and queried
with `#print axioms`. This checkpoint does not include the later right-election,
root-continuation or Hessian-realization consumers.

## Actual complete verification

The downloaded pinned Lean 4.35.0 toolchain and the repository manifest were
used without changing the public Lake configuration. The single shared-lock
batch is recorded in
`logs/20261205T182217.500196Z-physical-election-prepublication/result.json`.

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.PhysicalElectionChecks | 0 | 10.014 s |
| lake build | 0 | 1.879 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/PhysicalElectionChecks.lean | 0 | 2.730 s |

All five source hashes are identical before and after this batch. The fresh
strict output has exactly the twenty expected signatures and twenty expected
axiom reports, with no missing, unexpected or repeated names. Every reported
axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`. The report
SHA-256 is `1a5b2e1a07f140d3d16ca79d10020fca6d2ac11ba74adfd2cb187b630a7bb1e5`;
the fresh strict output SHA-256 is
`933c04c6e8a1eb636c3bbc220bcdf9325e975c55ba86e44c6442b2c42ee86b6a`.
The independent mathematical and name-by-name audit is in
`PHYSICAL_ELECTION_AUDIT.md`.

Reproduce the same four commands and exact-name checks with:

```sh
python CriticalEmbedding/NewBatch06/verify_physical_election.py
```

The optional `--toolchain-bin` flag selects an already installed matching
toolchain. Explicit and default Lake output includes inherited build advice;
the strict invocation above itself completed with warnings treated as errors.

## Preserved diagnostics and scope

The chart source has an actual Lake/strict record in
`logs/20261205T172143.159062Z-physical-compatibility-chart/`. The forms,
left-restriction and plane-election sources also have their individual
strict outputs under `logs/attempts/`. The left-restriction implementation
required four failed attempts before its successful fifth attempt. Its fourth
failure is the `physical-left-restriction-strict.log` from the separately
named `20261205T180646.744872Z-physical-compatibility-continuation` run. That
combined run had exit 1; the other consumer's successful commands within it
are accounted for only in the later group. No historical failed attempt is
counted as a successful check.

The independent example uses H=iI and actual columns to prove the complete
compatibility chart is -4z. The plane election retains one table sign, one
frame and one center. Its hypotheses still require the actual rank and
independent-reading inputs. The right root is unique in the finite complex
affine chart. These results do not assert a root uniqueness statement on all
of projective space and do not prove the global embedding theorem.

`logs/dependency-pins-20261205.json` independently records all ten manifest
package revisions against their actual Git HEADs, with clean tracked files.
Publication, complete byte readback and compilation of the downloaded fourth
group are recorded separately when those actions actually complete.

## Completed publication and downloaded verification

Commit `390285f369f4e53786cd272ccb2609dba6b7e463` changed exactly 37 owned
files. Every file was read back in full with matching contents and Git blob.
The independent downloaded snapshot, containing 1086 public baseline files
and 151 cumulative owned readbacks, started without a local build directory.
Its actual version, explicit Lake, default Lake and fresh strict commands
all exited 0 in 0.064, 57.715, 6.369 and 2.729 seconds respectively. The
five source hashes were unchanged; all twenty exact names and standard
axiom sets matched again. See fourth-publication-readback.json and the full
logs/20261205T183341.710349Z-postpublication-390285f/ command outputs.
