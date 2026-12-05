# Review of the intrinsic Gram host measure

The independently compiled source has SHA-256
`d3f34d5a0f477f5c558b9ef386d6e30b6440059a07b7b02e462e12660838d43d`.
Its two public declarations are `mixedStress_gram_host_hausdorff_bounds` and
`exists_gram_unit_immersed_mixed_stress_hausdorff_host`.

The compact comparison fixes the Gram form, projective coordinates, source chart,
ambient readout, guard and Haar measure. It applies the published B07 compact
immersion theorem to the normalized map and its local analytic left inverse.
The intrinsic measure is the Hausdorff measure of dimension `finrank ℝ Z` in the
original strong dual, restricted to the compact image. The same Haar measure is
first restricted to the model guard and then pushed forward. The two positive
finite comparison constants precede every model sublevel-bound hypothesis and
every test quadratic. The upper intrinsic estimate uses the comparison
from intrinsic measure to pushforward. Continuity on the compact guard gives
almost-everywhere measurability for the restricted measure. The ambient quadratic
sublevel set is closed. The last real-to-extended-real multiplication requires
only the nonnegativity of the comparison factor, even when the input bound
coefficient is a negative real. The theorem covers the empty guard and model
dimension zero.

The actual producer destructures one host from AH14b. Its chart, readout,
closed ball, finite raw-jet menu and exponent survive unchanged. For each Haar
measure the producer chooses the raw coefficient, threshold, positive integer
order, Gram multiplier floor and positive comparison factors before all
normalized original quadratics. The resulting exponent is the reciprocal
of that order, the new threshold is the old threshold times the Gram
multiplier floor, and the resulting Hausdorff coefficient is the product of
the reverse comparison constant and the inherited Gram sublevel coefficient.
The model dimension is the finrank of the full pivot-data product with the
free coordinate space, five below the ambient covector dimension. Its closed
ball has positive radius and contains its indicated center. The global
pencil transversality and metric hypotheses remain inputs. No material-family
constant, physical sampling density, or assertion for the full Gram sphere is
derived.

## Independent verification

A fresh output prefix excluded the previous GramHost object. The five B07
prerequisite entries recorded in `Logs/independent/receipt.json` match their
source SHA-256 hashes, Git blob IDs and object SHA-256 hashes.
The independent source compilation and the separate two-name signature
and axiom query completed successfully in 9.94 seconds. The source log is
empty and each axiom query returned exactly `propext`, `Quot.sound` and
`Classical.choice`. The raw full-signature and axiom log has SHA-256
`faea5567caeeac096b9cff8f462f951dcd450cc882d4f8467bb2d2cec563f290`.
The independent receipt has SHA-256
`a555baa7a4200f4608f3f8bca73396965fbdbe57b57e201da330ec947dffd1cf`.

The author's two earlier attempts diagnosed the Lean 4.35 spelling and
implicit arguments for the monotone multiplication step. The original
quantification over every real model-bound coefficient is retained.


## Aggregate verification

The explicit Lake build completed 2,965 jobs in 24.200 seconds,
and the default build completed 2,608 jobs in 1.542 seconds.
The standalone strict query completed in 2.648 seconds and its raw
output has SHA-256 `a374817aed4dab9584feee18d04b461d621c8c5533797349739f8e7cd7d6dab8`. All three commands returned exit code 0.
Every one of the 2 requested names appears once with the three standard
axioms in the standalone query. All 83 input SHA-256
hashes and Git blob identities agree before and after the commands and in
the independent readback.
