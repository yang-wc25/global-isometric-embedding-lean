# Continuation validation record

This is a live record for the second B01 packet. Its production scope is the
three jet adapters in the parent directory and eleven production sources in
this directory. `All.lean` assembles these dependencies; `Checks.lean` lists all
70 hand-written public declarations by exact name. `ActualHosts/` is a later
scope and is not imported by this packet.

The compiler is Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The unchanged manifest pins Mathlib to
`56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding to
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The B07 jet inputs are the actual
published files at `bc6d492ec9c5960e8c165b3aa7f051f61dc71361`. The original
rectangular Schur proofs and the physical contraction imports are reused
directly. Their source hashes and compiled-artifact hashes are recorded in the
intake and audit receipts.

## Completed checks

* The four-source batch `continuation-host-chain-01` strictly compiled the same
  submersion chart, the actual ordinary-host producer, the compact host guard
  and the produced finite-jet floor. Each returned zero with unchanged source
  hashes. [Actual receipt](../Logs/continuation-host-chain-01/receipt.json)
* The independent geometry batch rebuilt `RankStratumChart`,
  `SubmersionRankChart` and `OrdinaryHostProduction` in a fresh output directory,
  then queried their declarations and the two verified compact-guard
  consumers. All four commands returned zero. All 30 requested signatures and
  axiom closures were present and used only the three standard axioms.
  [Independent receipt](../Logs/continuation-archive/schur-independent/receipt.json)
* The final PC1 source was independently rebuilt and its seven declarations
  were queried. Both commands returned zero and all seven closures used only
  standard axioms. [PC1 receipt](../Logs/continuation-archive/pc1-independent/receipt.json)
* The dimension source has both the author's strict source/axiom checks and a
  separate strict rebuild by the lead. The lead's source check returned zero
  even though the following first PC4b attempt failed; these are separate
  entries in the same receipt. [Author's two queries](../Logs/continuation-archive/dimension-author/receipt.json)
  · [Lead's actual source result](../Logs/continuation-pencil-host-01/receipt.json)
* The three jet sources, their two published B07 imports and the complete jet
  audit were built in sequence. All six commands returned zero; all 15 public
  declarations were queried. An independent reviewer rechecked their complete
  source bytes, logs and correspondence to the earlier same-byte rebuild.
  [Published-dependency rebuild](../Logs/continuation-archive/jets-published/receipt.json)
* The local-predicate chart has a strict source check and six exact signature
  and axiom queries. Its maps preserve the original ambient point on the
  declared source and target. [PC4a receipt](../Logs/continuation-archive/reuse/predicate-receipt.json)
* The two projective-pencil declarations have a successful strict source
  build. The final mixed-stress source also has a strict zero-exit build, and
  the producer's PC1--PC3 signature/axiom query covers all 14 declarations with
  standard axioms. The independent PC2/PC3 rebuild also returned zero, followed
  by ten exact queries including all three PC4b declarations. All ten closures
  contained exactly the three standard axioms; the three commands took 13.03
  seconds under one lock. [Independent final pencil receipt](../Logs/continuation-archive/pencils-independent/receipt.json)
* The original square-pencil host producer has a successful strict source
  check and three exact signature/axiom queries. The output includes ordinary
  accumulation, actual corank-two charts, the derived host dimension and a
  compact coordinate jet guard. [PC4b source and query receipt](../Logs/continuation-pencil-host-02/receipt.json)
  · [Exact closure review](../Logs/continuation-pencil-host-02/axiom-review.json)
* The canonical explicit `Continuation.All` and `Continuation.Checks` Lake
  targets completed all 2,684 jobs with exit zero. All 70 exact declarations
  were present in the actual kernel output, each with only the three standard
  axioms. Compiler time was 110.926 seconds; the preceding shared-lock wait was
  701.717 seconds. All 47 frozen source/configuration inputs were unchanged.
  [Actual canonical build](../Logs/lake-continuation-01/continuation.log)

## Completed aggregate gates

All 14 production sources have successful strict results matching their final
source hashes. The independent pencil check and all three aggregate gates are
complete. The default `lake build` returned zero after 2,608 jobs in 2.139
seconds. The separate strict query of the canonical Lake artifacts returned
zero in 3.867 seconds: every one of the 70 requested declaration names occurred
exactly once and each transitive axiom set was exactly `propext`,
`Classical.choice`, `Quot.sound`. Its raw log SHA-256 is
`f8341e5e90b3536db4fff2e7344a98afd1ca3b0ea0b610a654529b312a51d6e3`.
All 47 frozen source/configuration inputs remained identical throughout the
three gates. [Full command receipt](../Logs/lake-continuation-01/receipt.json)
· [Exact-name closure review](../Logs/lake-continuation-01/exact-axiom-review.json)

Subsequent synchronization through main
`503412ca3a8185d22246ae2d2cffee9ab0a7abe5` verified the exact newly published
blobs without changing the owned path, the public entry, Lake configuration
or any frozen input. Detailed per-file synchronization receipts are archived
under `Logs/continuation-archive/main-sync/`. Publication uses an explicit
file allowlist and excludes every `ActualHosts/` source, including successful
candidate work from that later scope.

The reusable command is `Verification/build_continuation.py --lake <lake>
--label <label>`. It records the actual commands, queue time separately from
compiler time, the entire project-source import closure, source hashes before
and after each gate, raw logs and their hashes. It runs the explicit
`Continuation.All` and `Continuation.Checks` Lake targets, `lake build`, and a
strict new-process query of the canonical Lake artifacts. It takes the shared
lock only once per finite sequence and starts no further command in that lock
interval after 35 seconds.

The frozen first packet's mathematical source files have not been changed.
`Verification/verify_sources.py` now supports a maximum of four sequential
checks in one short shared-lock interval, takes the source snapshot after
acquiring the lock, and still rejects a failed command or changed source.
There is no nested lock, network request while holding the lock, new team,
scheduled job or automatic wakeup.

## Interpretation

These are local ordinary-rank and original-quadratic results under a genuine
specified transverse high-node hypothesis. They do not produce that geometric
high node, the signed opening, the positive Gaussian phase, or material-family
uniformity. The menu in this packet has arbitrary finite directions and a
specified coefficient normalization. The unit-ray consumer is a later direct
application of B07's published result. The default project target remains a
definition of the requested proposition; a successful default build is not an
end-to-end proof of Theorem 1.

Failed elaboration, linter failures and explicit interruptions are preserved
as failed attempts. A compiler error-recovery diagnostic is never used as a
successful axiom closure. No custom axiom, `sorry` or `admit` was added to any
production source.
