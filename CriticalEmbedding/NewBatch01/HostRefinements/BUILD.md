# Same-witness refinement packet: executed verification

This scope contains four production sources and eight public theorems. The
exact source hashes, Git blobs and declaration names are frozen in
[Exports.json](Exports.json). Its aggregate imports and kernel queries are
[All.lean](All.lean) and [Checks.lean](Checks.lean). This is not an
end-to-end proof of the prescribed-metric embedding theorem.

## Mathematical scope

| Source | Public declarations | Verified statement |
|---|---:|---|
| QuadraticNormalization | 3 | The fixed original homogeneous coefficient norm detects zero and obeys the scalar law. Nonzero jets for every normalized original form imply nonzero germs for every nonzero original form on the same host. |
| MixedStressSublevel | 1 | One actual mixed-stress chart and one positive-radius compact ball carry both the original finite jet floor and every coordinate Haar sublevel bound. |
| ImmersedOrdinaryHosts | 2 | One actual Schur-rank chart carries its analytic ambient left inverse, derivative splitting, original quadratic germs, and then the compact-guard jet and Haar estimates. |
| QuadraticPersistence | 2 | On a supplied jointly smooth material family, reference-slice analytic nonzero original germs produce one finite unit-ray menu, order bound and positive floor on a common open material neighborhood. |

The mixed-stress chart and the immersed Schur-rank chart occur in different
theorems. This packet does not identify their existential witnesses. The
later ImmersedPencils adapter performs the required actual predicate transfer
in a separate scope. AH10 requires an actual jointly smooth host family; it
does not construct that geometric family. The perturbed angular slices need
not be analytic for its finite-jet conclusion. The witness index may vary
within the fixed finite menu. Model Haar remains distinct from the physical
sampling law and from higher-dimensional ambient Haar.

## Completed strict and independent checks

All recorded Lean commands use the pinned Lean 4.35.0 environment, one worker,
and the unchanged Mathlib and globalEmbedding pins. They acquire the existing
shared build lock and release it between bounded batches. Exact executables,
timestamps, hashes, command arguments and outputs are in the raw receipts.

| Check | Actual outcome | Evidence |
|---|---|---|
| AH8a author source and exact three queries | Both commands exit 0; three standard-axiom closures | Logs/production/normalization/ |
| AH8b author source and combined AH8a/AH8b four queries | Both commands exit 0; four standard-axiom closures | Logs/mixed-stress-sublevel-receipt.json and its named raw logs |
| AH9 independent fresh source and exact two queries | Both commands exit 0; two standard-axiom closures | Logs/independent-immersed/ |
| AH10 author source and exact two queries | Both commands exit 0; two standard-axiom closures | Logs/production/persistence/ |
| Independent fresh AH8a, AH8b and AH10 sources, then exact six queries | Four commands exit 0, 19.177 seconds; six standard-axiom closures | Logs/independent-mixed-persistence/ |

The independent two-name and six-name batches are disjoint and cover the exact
eight exported names. Every queried closure contains precisely `propext`,
`Classical.choice` and `Quot.sound`. The independent inventory is
`Logs/independent-query-inventory.json`; the full boundary review is
[Audit.md](Audit.md). Source bytes matched the frozen inventory before the
canonical build was queued.

## Canonical gates

All three canonical gates completed under one bounded shared-lock batch:

| Gate | Actual outcome | Raw log SHA256 |
|---|---|---|
| Explicit All/Checks Lake build | Exit 0; 2933 jobs; 25.271646 seconds | caec511f9a4732e19b7ec814b485188e5987a03d5e8b2caa4ed317eae8e03f79 |
| Default Lake build | Exit 0; 2608 jobs; 2.324614 seconds | 150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d |
| Fresh strict canonical Checks | Exit 0; exact 8/8 standard-axiom queries; 3.399062 seconds | 0c838a8b408fc97c8d58c5f633e9508e280266aeaa5200e86048032ba55301ad |

All 68 recorded source/configuration inputs remained unchanged before and
after every command. Queue time before the batch was 275.909176 seconds.
The raw outputs are in `../Logs/lake-host-refinements-01/`; its receipt SHA256
is `78dd109b05f7a09009cde4925941c6697297dd69e57c9214e0a8a748a36b4226`.
The independent reviewer verified the eight exact names in both canonical
outputs and the complete input snapshot. The default target's existing
module-import advisories remain in the raw log; this does not change the
strict eight-name query's exit 0 or imply a proof of that target proposition.

## Publication boundary

The predecessor twelve-name ActualHosts packet is published as
`76851e705cadfebd76bd49e13e9984aedb412afc`; its 64 changed files were read back
in full with matching content and Git blobs. Its receipt is
`../Logs/publication-76851e70.json`. RadialHosts and ImmersedPencils are later,
separately registered work and are excluded from this eight-name packet.
Only CriticalEmbedding/NewBatch01 paths are eligible for publication. The
public root remains a definition of the requested proposition, and the main
theorem remains open.
