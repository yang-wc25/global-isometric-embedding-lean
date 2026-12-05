# Verification of the same continued physical root and spectrum

This seventh group consists of three production sources and one independent
check source. Its four public theorems are H7, H8, H9 and H10, with the exact
signatures and ownership boundaries frozen in NEXT.md before implementation.
It selects one compatibility root and one interpolating Hessian, transports
independence and positivity for their actual columns, and identifies the
actual signed spectrum. Neither an actual Schur family nor a physical speed
floor is supplied by this group.

## Actual complete verification

The pinned Lean 4.35.0 toolchain and existing package cache were used under
the shared compiler lock. The following commands all actually completed.

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.066 s |
| lake-explicit | 0 | 13.556 s |
| lake-default | 0 | 2.138 s |
| strict-axioms | 0 | 2.121 s |

The default Lake target is still the shared target proposition; its success
is not a proof of the unrestricted Theorem 1. The explicit target is
CriticalEmbedding.NewBatch06.PhysicalRootSpectrumChecks. The fresh final
Lean process uses -j1 -DwarningAsError=true. Legacy advice in the Lake
build logs is preserved and is not described as warning-free.

## Frozen source hashes

| Source | SHA-256 before and after |
|---|---|
| PhysicalRootHessian.lean | `161c3c18078517824064ddf4e10093d17d701e4010f606ef1b829d4b13e060b5` |
| PhysicalGramPersistence.lean | `d34501e5ad0e1817f23184dc7e6a68c978572d4cace8919d6552efa08cfb2ed8` |
| PhysicalRootSpectrum.lean | `8c3b52e7ca9904ac4ed6ea511ab2cf43ba747548c9bc37ea1537f50c1e879ce4` |
| PhysicalRootSpectrumChecks.lean | `43632f317e1ea8dc26afac914dcd4663037fa7cd025ef0cd267d30738956d39c` |

All four expected public signatures and all four axiom lists were compared
by name, not just counted. Each list contains only propext, Classical.choice,
and Quot.sound. The independent audit also checked the full interfaces and
scanned actual Lean code for proof holes, custom axioms and unsafe use.
See PHYSICAL_ROOT_SPECTRUM_AUDIT.md for the mathematical review.

Complete raw evidence is in `logs/20261205T190736.522164Z-physical-root-spectrum-prepublication/`.
The result SHA-256 is `163d4526ffe25be4f884ceaddabe2675579ffd821e725eb4b874aab3cce87c27`.
The strict output SHA-256 is `4b165665a8b1e6b8dded834c98300bf7f60429b5f6bab72493b7def4328d8959`.

## Failed attempts retained

PhysicalRootHessian initially failed strict compilation on three unused
DecidableEq section variables in private smoothness lemmas. Each lemma now
explicitly omits that unused instance; no linter was disabled.
PhysicalGramPersistence initially failed on one redundant change tactic,
which was removed without altering the statement. Both original failed
outputs and all three successful production outputs remain in logs/attempts.
PhysicalRootSpectrum passed its first strict invocation.

## Reproduction and publication status

Run `python CriticalEmbedding/NewBatch06/verify_physical_root_spectrum.py`
with the pinned toolchain, or pass its --toolchain-bin option. It records
commands, exit statuses, source hashes, exact declaration names and axiom
sets. This record certifies prepublication verification only. A main CAS,
full changed-file readback and a downloaded empty-build snapshot are
recorded separately after they actually occur. H11-H14 and any later
consumers are excluded from this group's four-name scope.

## Actual downloaded postpublication verification

The complete29-file readback at b74fc0943d1597a7ea45ca996b894b68a3b8a6b0
was materialized in a separate1215+227-file snapshot with no local build
artifacts. The downloaded verifier returned0 for version, explicit Lake,
default Lake and fresh strict, taking0.065,79.181,6.294 and2.071 seconds.
All four source hashes and all four exact signature/standard-three axiom
reports match. Full evidence is in seventh-publication-readback.json and
logs/20261205T191832.678173Z-postpublication-b74fc09/.
