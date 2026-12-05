# Second-group actual verification

The group is exactly PhysicalGram, ConjugateInertia, PhysicalPairRestriction,
QuadraticRatioBracket, SelectedFrame and ContinuationChecks. The fixed Lean,
Mathlib and globalEmbedding pins are unchanged from the first publication.

Each production source has a matching successful strict Lean receipt.
The independent final audit of all 35 public declarations began at
17:14:14.646789 UTC on 2026-12-05 and exited 0 in 3.078 seconds.
The exact names, source hashes, complete signatures and individual axiom lists
are recorded in CONTINUATION_AUDIT.md and its linked raw audit log.

The root then ran the actual complete second-group sequence under one shared
compiler lock and LEAN_NUM_THREADS=1:

| Command | Exit | Actual elapsed |
|---|---:|---:|
| lean --version | 0 | 0.066 s |
| lake build CriticalEmbedding.NewBatch06.ContinuationChecks | 0 | 23.848 s |
| lake build | 0 | 5.116 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/ContinuationChecks.lean | 0 | 3.078 s |

The before/after hashes of all six source files agree. The final process
printed 35 axiom reports, with exactly propext, Classical.choice and
Quot.sound and no forbidden axiom. All command outputs are under
logs/20261205T171848.694945Z-continuation-prepublication/; result.json there
contains the exact commands, source hashes and axiom count. Reproduce with:

```sh
python CriticalEmbedding/NewBatch06/verify_continuation.py
```

Original frame production is consumed from the published original P04 module,
not copied. The positive Hessian existence and physical ordinary opening are
still upstream obligations. PhysicalPairSpectrum, SpectralCenter and subsequent
compatibility/election modules are not included in this 35-declaration count.
No statement here is a proof of the unrestricted embedding theorem.

## Publication and isolated verification of the downloaded bytes

Commit af9b4fe67dd755247e8c2466f095686384d8de0a published this group with
41 owned changes, all fully read back with matching Git blob hashes.
The isolated downloaded verifier subsequently completed version, explicit
Lake, default Lake and fresh strict 35-axiom checking with four exit-0
results and unchanged six-source hashes. Actual times were 0.065, 50.816,
7.201 and 3.492 seconds respectively. PUBLICATION.md and
second-publication-readback.json record the exact immutable snapshot and
complete logs/20261205T174147.014378Z-postpublication-af9b4fe/ receipt.
