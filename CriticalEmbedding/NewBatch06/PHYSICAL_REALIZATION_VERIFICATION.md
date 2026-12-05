# Fifth group: right election, physical roots and local Hessian realization

This group has five production sources and one independent check source:
PhysicalRightIndependence, PhysicalRightElection,
PhysicalCompatibilityContinuation, PhysicalHessian,
PhysicalSpectralRealization and PhysicalRealizationChecks.
There are exactly seven public theorems: one right-independence theorem,
one election theorem, two physical-root continuation theorems, two Hessian
interpolation theorems and one local weighted-spectrum realization theorem.
No new public definition is introduced in this group.

## Actual verification commands

The single shared-lock verification run is
`logs/20261205T182923.532949Z-physical-realization-prepublication/`.

| Command | Exit | Elapsed |
|---|---:|---:|
| lean --version | 0 | 0.065 s |
| lake build CriticalEmbedding.NewBatch06.PhysicalRealizationChecks | 0 | 12.484 s |
| lake build | 0 | 1.772 s |
| lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/PhysicalRealizationChecks.lean | 0 | 1.971 s |

All six checked source hashes agree before and after the commands. The fresh
strict output has precisely seven expected signatures and seven expected
axiom reports, with no missing, repeated or unexpected names. Each transitive
axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`. The result
JSON SHA-256 is
`13a518cc38303f70e8c5527a558a4d910296163289db7697c3fae61904846588`.
The independent review of raw outputs, exact names and mathematical scope is
`PHYSICAL_REALIZATION_AUDIT.md`.

Reproduce the commands and exact-name checks with:

```sh
python CriticalEmbedding/NewBatch06/verify_physical_realization.py
```

The optional `--toolchain-bin` chooses an installed matching toolchain.
The inherited package import advice in Lake logs is retained. The final
strict process itself passed with warnings treated as errors.

## The same physical data and the remaining boundary

The given real-linear position and covector maps retain the original right
pair. Positive real Gram rank proves that pair is independent. One election
chooses a common sign for the second right vector and preserves the same
left frame, quadratic spectral center and real interval. At each fixed
real parameter it supplies the actual complex compatibility chart.

Physical root continuation pulls the original smooth implicit-root producer
back along the four evaluated matrix families. It gives one common smooth
neighborhood and joint local graph uniqueness; the right space needs no
topology. It does not assert global root uniqueness after perturbation.

The two Hessian theorems directly reuse the original published marked-phase
producers. Their hypotheses concern the actual position and covector
columns. Their conclusion constructs the interpolating H, with symmetric
transpose and positive imaginary weight. H is never an extra input to
these existence statements.

PhysicalSpectralRealization fixes one interior point of the already supplied
compatible positive interval. It produces H and the actual weighted signed
spectrum on a neighborhood of that point, together with the equality of the
actual ratio germ and derivative to the selected plane curve. Its conclusion
does not cover the old closed interval's endpoints. The later H4/H5/H6
consumers explicitly shrink the interval into that neighborhood and are
excluded from this fifth group's seven-theorem count.

## Individual attempts

R4 and E2 each passed their first individual strict check. H1/H2 have their
own successful Lake and strict record. R5's individual Lake and strict
commands succeeded inside a combined run whose overall status was 1 because
the separate R3 command failed. That overall failed record is preserved and
is not described as a successful run. H3's first strict attempt failed on
type inference for a constant matrix column; the explicit type annotation
in its second attempt resolved that failure, and the second strict command
actually exited 0. Both raw attempts are retained.

The original Schur opening and initial physical rank/reading production,
uniform physical speed estimates, and the unrestricted embedding theorem
remain separate obligations. The shared root still defines its target
proposition rather than proving Theorem 1.

## Completed publication and downloaded verification

Commit44cbd33f690da29e857d2129bd506921b178a64b changed exactly 37 owned
files, all downloaded with exact content and Git-blob matches. Its separate
downloaded snapshot contains 1157 verified public baseline files and 182
cumulative owned readbacks, with an initially absent local build directory.
The actual version, explicit Lake, default Lake and fresh strict commands
all exited 0 in 0.065, 102.378, 5.838 and 2.024 seconds respectively. The
six source hashes were unchanged and all seven exact signatures and standard
axiom sets matched again. Complete raw evidence is in
fifth-publication-readback.json and
logs/20261205T184822.467048Z-postpublication-44cbd33/.
