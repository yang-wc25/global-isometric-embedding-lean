# Sixth group: one elected chart and one closed realized spectral window

Three production theorems are checked together: the same-center inner
bracket, the physical spectral window at that center, and the elected
physical spectral chart. Their files are InnerSpectralBracket,
PhysicalSpectralWindow and ElectedPhysicalSpectralChart. The independent
ElectedSpectralChartChecks prints exactly these three signatures and their
transitive axiom lists.

## Actual complete verification

All four source hashes remained unchanged throughout the shared-lock run
`logs/20261205T184655.714641Z-elected-spectral-chart-prepublication/`.

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.ElectedSpectralChartChecks | 0 | 11.616 s |
| lake build | 0 | 1.821 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/ElectedSpectralChartChecks.lean | 0 | 1.972 s |

The three expected signatures and three axiom reports match the three public
source declarations by their full names, without omissions or duplicates.
Each axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`.
The result JSON has SHA-256
`315bf6353bb5c7a62765dc1d53d7bc41ce87e63bfc08afed4232079d81b6818e`;
the fresh strict output has SHA-256
`825a77d63b7d1c7b71656c1eb556ea8e2542446626a5f3823d8422c03decb99f`.
The independent mathematical and raw-output review is
`ELECTED_SPECTRAL_CHART_AUDIT.md`.

Reproduce the full sequence with:

```sh
python CriticalEmbedding/NewBatch06/verify_elected_spectral_chart.py
```

All three production sources passed their first individual strict attempts;
those immutable attempt outputs are also retained. The complete combined
check above has its own actual outputs and is not inferred from those attempts.

## Witnesses and scope

The Hessian produced near the elected center need not be valid at the old
interval endpoints. The inner-bracket theorem therefore shrinks both ends
strictly inside the old interval and constructs a new positive margin.
It retains the original center and the original function value there.

The physical-window theorem uses one H from the actual local interpolation
producer. Its Gram identity is a neighborhood equality of the actual ratio.
Passing that equality to neighborhoods of nearby points justifies the
derivative transport at every point of the new closed interval, including
its endpoints. The unique center supplied by the scalar theorem is then
identified with the already fixed center, not used as a second choice.

The elected-chart theorem calls the right election once and the physical
window once. Its actual real right pair is the original pair or a common
sign change of the second vector, and it proves their independence. It keeps
one left frame, one quadratic irrational, one center and one H. On the same
new closed interval, the actual complex right chart has its finite simple
root while the actual weighted operator has the positive and negative
spectral values, ratio, derivative floor, endpoint margins, unique center
and inverse estimate stated in the theorem.

The initial physical rank and independent-reading assumptions are still
inputs. The theorem does not produce the actual Schur-opened family, a
material perturbation's uniform speed estimates, or the global embedding.
The later physical-root/Hessian/Gram consumers have separate source counts
and verification records.

## Actual downloaded postpublication build

The fixed commit34763f93c4340e6be3fc2671ea75a0f039c7e28b was fully
read back before constructing the independent1186+204-file snapshot.
Its build directory was initially absent. The downloaded verifier then
returned0 for version, explicit Lake, default Lake and fresh strict, taking
0.064,107.011,7.213 and2.224 seconds respectively. All four source hashes
were unchanged, and exactly three signatures/standard-three axiom lists
were reproduced. Full raw output and publication scope are recorded in
sixth-publication-readback.json and the postpublication-34763f9 log directory.
