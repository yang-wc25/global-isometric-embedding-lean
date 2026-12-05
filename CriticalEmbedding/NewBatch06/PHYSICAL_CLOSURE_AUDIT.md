# Independent release review of the crossing certificates and physical divisor bound

The release check compiled the two crossing certificates and three existing election declarations together with the two smooth hitting-time results, the two arithmetic estimates and the physical divisor theorem. Seven declarations are new. The individual audits retain the mathematical arguments, assumptions and original compilation records for their respective results. [Crossing certificates](PHYSICAL_CROSSING_CERTIFICATE_AUDIT.md) · [Smooth hitting time](PHYSICAL_ROOT_TIME_AUDIT.md) · [Arithmetic bound](QUADRATIC_DIOPHANTINE_AUDIT.md) · [Physical divisor reserve](PHYSICAL_ROOT_DIVISORS_AUDIT.md)

## Joint compilation

The version check, explicit Lake build, default Lake build and fresh standalone Lean check with warnings treated as errors each exited 0. The raw logs give elapsed times of 0.065, 4.335, 1.877 and 2.328 seconds. The nine independently computed file digests matched the recorded values before and after the build.

| Source | SHA-256 |
|---|---|
| PhysicalCrossingCertificate.lean | `3ff8d166774fbb90c8879d567b9be6993941d6f385084cd0fba7211ab17f73df` |
| PhysicalPlaneElection.lean | `93fb09ee078d867cb60b41c87cabd9afc929409570403b6579b3bdf4158bde31` |
| PhysicalRightElection.lean | `8a32b569554fa45b46814c67fcc33e6a251a8800f93ff08028285b7cd28de14e` |
| ElectedPhysicalSpectralChart.lean | `2261ab7ca4c1cdae151a8b0f10250dea41bbbb280ff39ed55a80e8bd201bcf6d` |
| SmoothBracketTime.lean | `26de4ba9937ecede2657b15070f18ca32f46f02c1c89ee9b5f78e91783735128` |
| PhysicalRootTime.lean | `5fcc95a1295dd30ac3fe9fb61e5a34440e25dab95f469e88f22f3e91996f3c92` |
| QuadraticDiophantine.lean | `12a3d667b63f70eb2b448f7bb3d90d7ca2afe6ca55b7ca5f16a16ab1f28b3fb1` |
| PhysicalRootDivisors.lean | `9a68d58e1c038258f4b26cccae1ce73ebde05171cc337c69a8308e50f942f20c` |
| PhysicalClosureChecks.lean | `d199d22df87409b360fdae0aecae7655d32e98ae82e2ed055d2f054cd17bb521` |

The fresh strict output printed one full signature and one axiom report for each declaration below, all in the namespace `CriticalEmbedding.NewBatch06`. In every case the reported dependencies were exactly `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Coverage |
|---|---|
| `exists_physical_crossing_certificate` | New common crossing certificate |
| `exists_physical_right_crossing_certificate` | New right-pair certificate |
| `exists_physical_plane_election` | Refactored existing theorem |
| `exists_physical_right_election` | Existing direct consumer |
| `exists_elected_physical_spectral_chart` | Existing transitive consumer |
| `exists_contDiffOn_bracket_time_of_residual` | New scalar time selection |
| `exists_smooth_continued_physical_spectral_time` | New smooth physical time |
| `exists_quadraticSurd_diophantine_bound` | New arithmetic bound |
| `exists_uniform_quadratic_shifted_floor` | New shifted occupation bound |
| `exists_uniform_physical_shifted_divisor_reserve` | New physical divisor reserve |

The historical source, the current plane-election declaration and the downstream source files were checked independently against the archived pre-refactoring bytes. The 1,472-byte public declaration matched, the 1,220-byte proof suffix beginning at `have hA` matched, and the complete right-election and elected-chart files matched. The verifier recorded the same results before and after the build.

The result SHA-256 is `72f540e3f52b6bbe59c8bffb4d5510c7ad22bf62cb22422cbe9231f011e4d47c`. The strict output SHA-256 is `426d1f6f9bd8e6e271d76e623d276d3cc6856a753d3e921bf278eea5ea15ce7f`. [Joint verification report](logs/20261205T203718.399970Z-physical-closure-prepublication/result.json) · [Fresh signatures and axioms](logs/20261205T203718.399970Z-physical-closure-prepublication/strict-axioms.log)
