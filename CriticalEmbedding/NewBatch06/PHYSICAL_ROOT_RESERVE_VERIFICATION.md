# Verification of the complete same-root spectral reserve

The eleventh source group contains exactly one public theorem in one
production source and one independent check. H17 calls H15 once and H16
once, retaining one root g, one Hessian H, the same time interval, fixed
quadratic target, endpoint margin and inverse estimate. One genuine closed
parameter ball supports all of these conclusions and the uniform positive
lower/finite upper magnitude bounds for both actual signed spectral values.

## Actual complete gate

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 7.514 s |
| lake-default | 0 | 1.776 s |
| strict-axioms | 0 | 2.126 s |

The pinned Lean4.35.0 and package versions and the original shared compiler
lock were used. The explicit target is PhysicalRootReserveChecks; strict
Lean is a new -j1 -DwarningAsError=true process. Raw Lake advice is retained,
and default target still defines the main theorem proposition rather than
proving that unrestricted theorem.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| PhysicalRootReserve.lean | `c0ab459c525096763b0611687b53272fe257396216152eb9e1fcddd52b513c35` |
| PhysicalRootReserveChecks.lean | `1c9f4e3314988b83268dd860eda785bb5dbc43037af6fb0cac5bd0de8fdde7bc` |

Both source hashes stayed fixed. The exact public name appears once in the
full signature and once in the transitive axiom report. Only propext,
Classical.choice and Quot.sound occur, with no missing or extra names.
Independent review is PHYSICAL_ROOT_RESERVE_AUDIT.md, SHA-256
`0f1d7b1988c179a6af42000f990fd14c192d2b47ef594cfc49d16ab3711f1955`.
The result SHA-256 is
`72a0bcda9b6b6fd822d3d7c44af411cb4eaa1c56efe5b96a4e66bbebf70974ba`;
the strict raw log SHA-256 is
`e27339d1e2829fcd55e3e254a35e18ec9fe548029dc8a496c588fdcbe8f56423`.
Full raw output: logs/20261205T200125.289806Z-physical-root-reserve-prepublication/.

## Exact assumptions and limits

The explicit parameter and hypothesis block is byte-for-byte H15's:
1423 bytes, SHA-256
`0de375ae6263f526ab5cae66930fea9f47d26ab050d46670dfbcff96eb74f005`.
No compactness of the parameter ball, finite dimension, new physical family
or preassigned spectral prices are assumed. Its radius is the minimum of
the two produced radii. H17 does not claim a smooth chosen hitting-time
function or nonresonance at every time; those require later separately
verified consumers. Its first production strict check passed in3.436s.

Run verify_physical_root_reserve.py, with --toolchain-bin as needed.
Publication CAS, full readback and downloaded rebuilding are documented
only after they occur. All later complete-frame, smooth-time and arithmetic
groups retain their own exact-name scopes and hypotheses.
