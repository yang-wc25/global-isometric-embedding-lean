# Verification of the actual fixed and moving physical readings

H25/H26/H27 form the thirteenth source group: three public theorems in three production sources and one independent check. The actual four matrix formulas are derived from primitive data; neither their smoothness nor the desired central table equality is used as an input.

## Actual complete gate

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.068 s |
| lake-explicit | 0 | 20.908 s |
| lake-default | 0 | 1.927 s |
| strict-axioms | 0 | 2.177 s |

The pinned Lean4.35.0 and unchanged packages were used under the original shared lock. The explicit target is PhysicalReadingsChecks; default Lake also actually ran. The strict check used a fresh Lean process with -j1 -DwarningAsError=true. Legacy upstream warnings are preserved in the raw Lake log; the strict query log is warning-free.

## Immutable source bytes

| Source | SHA-256 before and after |
|---|---|
| FixedMaterialReadings.lean | `2c0a9243ec998efd60e81b42f8c05c9d585e5c8bae4eb68eb2438acff9425bb4` |
| FixedMaterialCentral.lean | `58e9816e0d8960ee61664b370e60b20338305b7fa17d5d16654cde5737f90aba` |
| MovingMaterialReadings.lean | `c2e4e99cba1b1661f493bb27f6be9dc45be134b3c47d89c883953c3a38ef53b2` |
| PhysicalReadingsChecks.lean | `b45f949d5115849e678acd58b851a9699ab96de54893bfecebad18c324ef7308` |

All four digests stayed fixed. Exactly three full signatures and three native transitive axiom reports matched the three planned public declarations. Every axiom set is exactly propext, Classical.choice and Quot.sound.

Full raw output: logs/20261205T204424.468109Z-physical-readings-prepublication/.
Result SHA-256: `5c8d46394c8951f32107b209834fb0889eaf317e7560bf42c0f5b0e796ce32c9`.
Strict log SHA-256: `f3bcbf14a75797bfeb39149d3bf6580eac2924a2ffd4c63b0e670df73499a6bd`.
Independent review: PHYSICAL_READINGS_AUDIT.md, SHA-256 `3e2d5a8b8300c8dcf6f1e5dae4e64f2e628d6d08219effcda9f3c9b2d8e85024`.

## Mathematical interpretation and remaining geometric obligations

H25 fixes Bhat,Dshape,Hmetric at one material point. Joint smoothness of the same angular covector, right frame and left frame gives the actual matrix entries through continuous-linear operations. H26 expands those same left rows in the stated target dual basis and proves both central table identities using R3; it needs no independent frame choice. External election tables still require identification with these computed tables.

H27 starts with the raw joint shape B(p,x). Mathlib parametric fderiv supplies smoothness of D_x B(p,m(p)) with p fixed. The original canonical metric right-inverse theorem and the same ambient Q produce all matrix entries on the given open host. No smoothness of this derivative family or of the final coefficient is assumed. Positivity and surjectivity are explicit on that host, which may be empty; the parameter space is not assumed complete or finite-dimensional.

The raw tensors, metric, actual material derivative, geometric kernel memberships, same opening and compatible trivializations must still be identified in the eventual application. The original opening/frame producer retains its ownership. These statements do not construct a global embedding or close unrestricted Theorem1. H28/H29 have their own later contracts and are excluded from this three-name scope.

## Preserved failed attempts

Each fixed-material source has two failed strict attempts before its successful third run. H27 first failed its Lake target because intro consumed a let-bound object instead of the final quantified index; its exact failed source and raw logs are archived under logs/attempts/20261205T203759.627875Z-MovingMaterialReadings-lake-strict/. Reducing the let bindings fixes only the proof. The full public statements remain byte-for-byte identical to their preimplementation plans. No failed run is counted as success.

CAS publication, complete readback and downloaded rebuilding will be recorded only after execution. The root default target remains a definition of the requested proposition, without its embedding witness.


## Thirteenth publication: downloaded empty-build verification passed

Commit `45d03991ff271ea8a7619afaffdba39ebe4a971e`, exact parent/expected SHA
`dba769b24b3f0da4dfdc4e3f36ea91ba9aaad533`, tree
`9f1ebbd0e6721289573c68dc09c5089b3e26d85f`; non-force CAS succeeded.
All 48 changed files were fully read back as identical UTF-8 and Git blobs.
Both complete parent/child trees and compare give exactly the 48 owned
paths (ahead 1, behind 0). The independent payload audit SHA256 is
`4e6436f5dc9d85ac57453566b6f12e7f391eddc443841d2381285e6447e24f37`.
Payload SHA256 `f3a0a966dbd7d47a6c635f46b6a7472b56202a11b9c3ee950561846b09603b35`,
465195 content bytes / 486541 serialized bytes.

The actual downloaded snapshot has 1549 verified external files and 427
verified owned files. It was assembled from the prior downloaded bytes
and new full remote readback, excluding unpublished local production.
The project build path was initially absent; a new empty target on `/tmp`
was created and linked before the actual downloaded verifier was run.
Logs: `logs/20261205T210807.566206Z-postpublication-45d0399/`.
Versions / explicit Lake / default Lake / strict native queries all exit 0,
with elapsed 0.117 / 77.430 / 7.937 / 2.381 seconds. All four source hashes
match before and after. Three full signatures and three actual axiom
queries contain only Classical.choice, Quot.sound and propext.
Result SHA256: `9b63788c3c91db7a9f2f94431f833fc76e174a467f5a2546c6bcea1d7a9ace50`.

This validates H25 fixed-material regularity, H26 the actual central
reference identities and H27 the moving-material partial-derivative
regularity. Original physical kernel sections, actual right-null data,
trivialization identities and the full unrestricted Theorem 1 remain
upstream obligations. H28/H29/H30 were only plans in this source packet.
