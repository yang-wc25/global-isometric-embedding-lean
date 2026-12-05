# Independent review of the physical crossing certificates

## The physical data and the chosen frame

The matrix theorem assumes real rank at least nine for the real part of the actual position–covector Gram matrix and linear independence of the three readings at some real covector. The inertia theorem is called once and gives one common choice of the original or conjugated matrices. In the conjugate case the existing independence equivalence transfers the same input witness to the selected tables. The original positive crossing-frame theorem is then called once. Its selected a, c₀ and c₁ give independent readings at a, positive diagonal evaluations at a and c₀, and orthogonality between a and c₀. On the entire real line the two compatibility readings at (a,c₀+s c₁) vanish and the imaginary Gram reading there equals s. The proof uses the positive five-dimensional subspace to obtain the frame. It does not require a to belong to that subspace.

The right-pair theorem applies the matrix theorem once. The real rank bound implies positive rank, so the existing right-independence theorem applies to the original pair. A common sign change of the second real vector realizes conjugation of both tables and preserves independence. The resulting single d and single frame witness give all the stated properties for the actual matrices evaluated on b₁ and d. A later consumer that needs agreement between two constructions must use these explicit witnesses in both constructions. Independent choices from two existential conclusions need not agree.

## The original consumers

The refactored plane-election proof obtains the tables and left frame from the matrix certificate and feeds its whole-line readings to the existing quadratic-center theorem. The archive records the original source as first published in commit `390285f369f4e53786cd272ccb2609dba6b7e463`. The original and current theorem declarations are byte-identical, including the binders, the entire conclusion and the final `:= by`. The 1,472-byte declaration has SHA-256 `ea1b1b4ee6f172354c118363153c4fe30f15bb90ce39107e83c9f418e84838bb`. The remaining 1,220 bytes beginning at `have hA` are also byte-identical, with SHA-256 `92e83786912582649a3a4fe079481d2a69dda14992e7645e8c7fec89c5edb570`.

| File | Bytes or version | SHA-256 |
|---|---|---|
| PhysicalPlaneElection.lean | Historical, 3,981 bytes | `24a200194cea904813d541a4df7d249e27d5d9e9ed4862d4aee6c3a32bd61c18` |
| PhysicalPlaneElection.lean | Refactored | `93fb09ee078d867cb60b41c87cabd9afc929409570403b6579b3bdf4158bde31` |
| PhysicalRightElection.lean | 4,719 bytes, matches archive | `8a32b569554fa45b46814c67fcc33e6a251a8800f93ff08028285b7cd28de14e` |
| ElectedPhysicalSpectralChart.lean | 6,504 bytes, matches archive | `2261ab7ca4c1cdae151a8b0f10250dea41bbbb280ff39ed55a80e8bd201bcf6d` |

These certificates concern the supplied physical linear maps, rank and readings. Using them in a Schur opening for a given metric still requires identifying the physical covector coordinates with the original domain and constructing the required variation there.

## Individual compilation

The new certificate source, SHA-256 `3ff8d166774fbb90c8879d567b9be6993941d6f385084cd0fba7211ab17f73df`, passed strict Lean in 2.794 seconds. The refactored plane-election source passed in 2.854 seconds. The individual logs are `logs/attempts/20261205T194931.754248Z-PhysicalCrossingCertificate.log` and `logs/attempts/20261205T200129.233190Z-PhysicalPlaneElection.log`. The separate five-declaration verifier checks the two new certificates, the refactored plane election and the two existing consumers. It compares the historical source, public statement, proof suffix and downstream files before and after the build.

## Full verification

The version check, explicit Lake build of the audit module, default Lake build and fresh strict Lean invocation exited 0 in 0.064, 14.859, 1.822 and 2.122 seconds. The verification report's before and after digests matched all five files against the independent readback. The check source had SHA-256 `5f45e6cd8e191eb6c08f8913a3dfd897a21b76263cabd8bf43253682c0547c5a`. The historical checks passed on both sides of the build.

The fresh strict log printed one full signature and one axiom report for each of the following declarations under `CriticalEmbedding.NewBatch06`. All five depended on exactly `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Role in this build |
|---|---|
| `exists_physical_crossing_certificate` | New matrix certificate |
| `exists_physical_right_crossing_certificate` | New real right-pair certificate |
| `exists_physical_plane_election` | Existing theorem with refactored proof |
| `exists_physical_right_election` | Existing direct consumer |
| `exists_elected_physical_spectral_chart` | Existing transitive consumer |

The report SHA-256 is `e62678ff2b379c4291af9a30c209e7cf61766b314bddc40ad6373d1ef696f246`. The fresh strict log SHA-256 is `a9491899d76a64db05d06bd219be6e64b99fd13300deba6cecffe0af49f92667`. [Verification report](logs/20261205T201327.865727Z-physical-crossing-certificate-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T201327.865727Z-physical-crossing-certificate-prepublication/strict-axioms.log)
