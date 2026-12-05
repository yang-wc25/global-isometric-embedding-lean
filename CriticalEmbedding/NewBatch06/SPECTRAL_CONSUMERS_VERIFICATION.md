# Verification of the actual spectrum and unique-center consumers

The exact group consists of PhysicalPairSpectrum, SpectralCenter and
SpectralConsumersChecks. It has one public definition and five theorems.
Production and audit sources have individually completed strict Lean checks;
the independent final six-name audit began at 17:26:54.623689 UTC on
2026-12-05 and exited 0 in 2.072 seconds. It printed every full public
signature and every axiom dependency list. Only propext, Classical.choice
and Quot.sound occur. SPECTRAL_CONSUMERS_AUDIT.md gives the exact source
hashes and logs/attempts/20261205T171642.482676Z-SpectralConsumersChecks.log
is the complete original output.

The separate full sequence uses verify_spectral_consumers.py under the
single shared compiler lock. It runs the actual explicit Lake target,
the actual default Lake build, and a new strict Lean process, compares
all three source hashes before and after, and checks the exact six
signature and axiom names rather than only their count. The sequence
has now actually completed, with all four exit statuses equal to 0:

| Command | Exit | Actual elapsed |
|---|---:|---:|
| lean --version | 0 | 0.064 s |
| lake build CriticalEmbedding.NewBatch06.SpectralConsumersChecks | 0 | 7.747 s |
| lake build | 0 | 1.622 s |
| strict Lean SpectralConsumersChecks | 0 | 1.970 s |

The complete outputs and machine-readable report are under
logs/20261205T175659.935494Z-spectral-prepublication/. All three source
hashes are unchanged. The final fresh process reports exactly the six
expected signatures and six axiom lists, with no missing, extra or
duplicate name and no nonstandard axiom.

The interpolation Hessian in the physical-spectrum consumer remains a
specified object with explicit symmetry, phase equation and imaginary
positivity hypotheses. The unique-center theorem consumes an actual
derivative floor and endpoint bracket, and its plane specialization uses
the already proved G7 producer. These are distinct from proving the
existence of a physical Hessian, a Schur opening or the unrestricted
global embedding theorem.

## Immutable publication and postpublication reconstruction

The group was published in 6956dcbb70a8aac73a281b83a940c283be57aab1.
All 26 changed files were fully read back with matching contents and Git
blobs. A fresh snapshot built from those downloaded bytes completed the
same four-command sequence with exits 0/0/0/0 and actual times
0.064/40.299/7.026/2.236 seconds. The three source hashes and six exact
signature/axiom names match the prepublication records. PUBLICATION.md,
third-publication-readback.json and the complete postpublication-6956dcb
logs hold the immutable commit, parent, snapshot scope and raw evidence.
