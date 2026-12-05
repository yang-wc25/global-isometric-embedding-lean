# Same-family readout restriction verification

`Chart.lean` exports exactly
`CriticalEmbedding.NewBatch01.exists_smooth_family_readout_restriction`.
The source SHA256 is
`62e3cc38f5e4149a6fcd11544e547c673e43f7b562bf2d66f117cabc5ba19c79`,
Git blob `8e0a17384b0d71cdedc827a0290cde31ab2d1a87`.

The first actual strict source command exited 0, without diagnostics, in
3.411794694 seconds. Its exact signature and native axiom query exited 0
in 2.701985507 seconds. The five source/control inputs were unchanged.
Receipt `Logs/strict-01/receipt.json` has SHA256
`3bbdc8d4d5da185a44e100510fd70b9b175773ff2f08fdca05464d5b0ec4ecea`.
The actual resulting object has SHA256
`227c17e3808ae950914ca23bdce4309745201dbe7665dd5bf842d8314a2dd23a`.

The independent reviewer compiled a fresh copy from Mathlib prerequisites
and then ran the exact one-name query. Both commands exited 0 in 4.548
seconds together. Its receipt has SHA256
`4dae4c91276f2b73b6f18422abf08abc149be5b59cc87a3d588c3f654a6a3d3d`.
Author and independent query text is identical, SHA256
`c578f0f6a92d9d532cf0197f20ad987269dd8766f04bd603f2680cb66045ae9c`.
The only native axioms are `propext`, `Classical.choice` and `Quot.sound`.

No failed source attempt occurred. The subsequent canonical aggregate
really ran: explicit All/Checks completed2083 jobs in8.170430818 seconds,
the unchanged default root completed2608 jobs in2.090280808 seconds,
and the fresh strict one-name query completed in2.809368202 seconds.
All three commands exited zero with8 unchanged source/control inputs.
The receipt SHA256 is
`b30c71cf3b2d808800d937134b8ee123c5d0eb335a6ef7358e69928538865656`;
the explicit build raw SHA256 is
`edff58e6a7abe4b928421c63abe93b002aa8c8d89926b6f4a9c9028692655764`.
The canonical native query agrees byte for byte with the author and
independent query above. [Canonical receipt](../Logs/lake-reference-immersion-01/receipt.json)

The theorem only restricts the original neighborhoods of a given family.
It neither creates the physical equation nor proves the global embedding
theorem. Its separate independent review records the complete premises.
