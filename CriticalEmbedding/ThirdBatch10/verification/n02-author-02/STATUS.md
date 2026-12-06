# N02 actual native acceptance: author-02

The repaired N02 producer and three anonymous consumers have completed their planned native gates. The five commands ran from 21:13:53 to 21:16:27 UTC on 2026-12-06 and all exited 0. The original shared locks were acquired at 21:13:52. This scope adds one public theorem and three anonymous proofs to main; it does not prove Theorem 1.

## Accepted source and exact statement

The three canonical sources are IntegerCarrierJets.lean (5752 bytes), IntegerCarrierChecks.lean (3018 bytes, two examples) and IntegerCarrierTreeCheck.lean (3781 bytes, one example). Their Git blobs are respectively a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0, 3e14131f1d886362f9b943f45c2ddad725645539, and d1aa4195cee7343d1c7bd7fc9788630438223f84. The frozen 899-, 1225- and 992-byte no-body interfaces remain unchanged. Each was published and read back before its corresponding body was developed.

The public theorem normalized_carrier_fderiv_and_jet_bound has two independent type universes, arbitrary real normed source E and signed integer finitely supported multiplicities. It identifies the differential of the actual exponential carrier after normalization by that same nonzero carrier, and bounds every fixed k-jet by the exact surviving weighted (k+1)-phase jets. Wavelength and smoothness hypotheses are only on surviving labels. No completeness, finite-dimensionality, orientation or connectedness condition was inserted. The two original checks prove the literal integer-product identity and the 4H bound. The third check starts from original occurrences and the actual label map, retains repeated labels and signed cancellations, and derives the net budget instead of assuming it. It differentiates the same original product.

## Actual commands and diagnostics

| Command | Actual result |
| --- | --- |
| lake build CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks CriticalEmbedding.ThirdBatch10.IntegerCarrierTreeCheck | 2195 jobs, all three own modules Built, exit 0; seven consumer warnings |
| lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch10/IntegerCarrierJets.lean | exit 0, empty log |
| lake env lean -j 1 -R ../notes/audit ../notes/audit/CarrierNativeVerification.lean | exit 0; complete public type, producer axioms, both identical private proof replays and their axioms; two warnings |
| lake env lean -j 1 -R ../notes/audit ../notes/audit/CarrierTreeNativeVerification.lean | exit 0; complete three-universe tree type, identical private proof replay and axioms; five warnings |
| lake build | 2608 jobs, exit 0; seven existing module-import warnings |

The consumer warnings are three unused Complex.ofReal_div simp arguments and four deprecated if_pos/if_neg uses. They are preserved, not suppressed or misreported as strict successes. Only the public producer received the separate warning-as-error gate. The default entry imports Foundations.Target and checks the target proposition definition. It does not close Theorem 1 or check every other owner's unimported module.

All five actual axiom reports, covering the public producer twice and three distinct private proof replays, contain exactly propext, Classical.choice and Quot.sound. The private source replays are mechanically reversible to the actual anonymous declarations, including the complete proof bodies. No sorry, admit, custom axiom or unsafe declaration was introduced. The actual expanded type and axiom text remains in the raw logs; this document is not a substitute for those outputs.

## Provenance and immutable evidence

original-records.json contains all 35 files of the completed manual snapshot: the exact 26 inputs, runner, spec, receipt, five logs, and 8200-byte snapshot manifest. The 35 original contents total 142091 bytes. Each UTF-8 string reproduces its recorded byte count, Git blob and SHA-256 without normalization. The separate independent-native-review.md rechecks every original, the type and head identities, all actual exits and all five axiom lists.

The native spec names historical input base 8af627fbbff082f9bf6f72f49736efc8788897ed. The run used the same fixed controls and dependency closure with the explicitly recorded repaired producer and consumers. All 26 project/control/query inputs are equal before and after. All ten package heads and tracked cleanliness were checked before the run against the fixed manifest; no continuous immutability or post-run package cleanliness measurement is claimed. Lean was 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc; Lake was 5.0.0-src+eb6cafb. The source closure and unchanged controls were separately compared against main 0d15805485ff565dbad158b764bee1d405d503a8 before preparing this publication.

The earlier 5865-byte producer actually failed its first targeted build at 18:35:47 UTC. Its diagnostics and original source are preserved at e6d37a1cb76196aac7d446af6a9934164f8f861e. The 5752-byte source here makes only the reviewed API repairs and preserves the 899-byte theorem head. The historical candidate JSONs preserve the 21:03 source capture and 21:05 waiting observation; the later completed receipt is separate. No earlier waiting or failed record is rewritten as success.

J6d, J6e and N01.C2 have reviewed bodies and previously published interfaces but were not inputs or commands of this run. They require their own actual target, strict, full-type/private-axiom and default gates. The P04/B06 sources are existing producers, not new TB10 declarations. The two physical-ratio reviews identify the exact normalized-input derivative and when an existing B06 final-ratio floor permits a direct N01 application; actual physical matching, source law, buffers and common constants remain the responsible owners' obligations. Original Gaussian ownership has not been transferred. The public DAG remains unfrozen and the exact Theorem 1 remains OPEN.
