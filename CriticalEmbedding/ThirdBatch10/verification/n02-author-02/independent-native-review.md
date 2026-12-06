# Independent native acceptance of the repaired N02 producer and three consumers

I verified the existing run's completed receipt, its five complete raw logs and the manually archived snapshot. The recorded run on 2026-12-06 acquired both shared locks at 21:13:52 UTC, started at 21:13:53 and finished at 21:16:27. All five commands actually executed, in the specified order, and exited 0. No command timed out. This review launched no compiler or build.

## Inputs and execution

The receipt is 22825 bytes, Git 7861b7f5c9b55eabdafa2565777e0ffa9309fc90, SHA-256 8fb24725e15e1ce44d72682759227d6de139793f12aaa1d66f1d99af3e6d18a7. Its embedded spec equals the 4803-byte frozen spec, SHA-256 3b70ab3d12cbeb9909b07b7785c67c954341441284ae42f547959574ab099324. The 4678-byte runner hashes to 2f19514d1eba93a61e5fdc98d7d57d8c0d9eef0b3840989ae3636dfadb6b3cf2. The spec identifies 8af627fbbff082f9bf6f72f49736efc8788897ed as the source base. It tests the recorded input closure plus the specific repaired producer and consumers.

I matched each of the 26 specified input paths and Git IDs to both complete before/after identity arrays and recomputed byte count, Git blob and SHA-256 from disk. All matched. I compared all ten recorded package names and revisions to the frozen lake-manifest. The runner verified their Git heads and clean tracked state before the build. It did not record a second tracked-state check on all dependency working trees after the run. The two locks have recorded device 65040 and inodes 934756 and 934757. The runtime is Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, and Lake 5.0.0-src+eb6cafb.

| Step, UTC | Actual coverage | Raw bytes | SHA-256 |
| --- | --- | ---: | --- |
| 1. 21:13:53–21:15:02 | Targeted Lake build of IntegerCarrierChecks and IntegerCarrierTreeCheck, including IntegerCarrierJets. All three modules reported Built, 2195 jobs in the build. | 2173 | d24bf0b418d44f2eaaab5824b4f790e680e67d05f702e55ab84c031aeb15fdcb |
| 2. 21:15:02–21:15:13 | Fresh Lean source check of IntegerCarrierJets with -DwarningAsError=true. Exit 0 with empty stdout/stderr. | 0 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| 3. 21:15:13–21:15:42 | Full public producer type and axioms, two named replays of the original anonymous product and four-weight proofs and their axioms. | 2846 | d975812cedbd1dd066485dcb5752d8887569c7cf0c59ca433a811fc71c34262c |
| 4. 21:15:42–21:16:14 | Original-occurrence tree replay, full three-universe type and its axioms, plus public producer axioms again. | 3367 | 0d7cad0e0e3554f15e60d6e6b8681ec7a5298b031e4144834d030d54785e20a4 |
| 5. 21:16:15–21:16:27 | Default Lake build, 2608 jobs, including replay of the target definition. | 1859 | 6292ce8f121b855381620d80d94436ea5a57e873ed86c73fd4366323a0d869e0 |

The original raw logs retain seven target-build warnings. The two original examples each have one unused Complex.ofReal_div simp argument. The tree example has another unused occurrence and four deprecated if_pos/if_neg uses. The two non-strict replay commands repeat their respective two and five warnings. The default build reports five module-import warnings from GlobalEmbedding.Paper.InducedMetric and two from CriticalEmbedding.Foundations.Target. Only the producer received the separate strict warning-as-error command.

## Source, types and actual axiom output

| Actual source | Bytes | Git blob | Frozen head bytes / Git |
| --- | ---: | --- | --- |
| IntegerCarrierJets.lean | 5752 | a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0 | 899 / 7925e165b9fb8e4bb8b60cba7f657f844cbc5442 |
| IntegerCarrierChecks.lean | 3018 | 3e14131f1d886362f9b943f45c2ddad725645539 | 1225 / 3f0c0085a56e7ecd9cc780b4971d7647f88886e7 |
| IntegerCarrierTreeCheck.lean | 3781 | d1aa4195cee7343d1c7bd7fc9788630438223f84 | 992 / 0335237ba0641a6d9164b1c9d8e3bb618598a8a4 |

Extracting the public theorem head and removing the three proof insertions from the two consumer files reproduced the three frozen interfaces byte for byte. The private queries were 4360 bytes (Git 25d7fd168bb26ba4c682106099db20184f819cd9) and 4958 bytes (Git 12882438b196de78aaef0ee5fafdc0344dfeba2f). I reversed the private renames and compared all three complete anonymous declarations including proofs with the compiled sources. All matched. Scanning these sources and queries found no sorry, admit, new axiom or unsafe declaration.

Step 3 checked the complete producer type in two independent universes. It quantifies an integer finitely supported multiplicity, a real normed model, positive scale and phase regularity on surviving labels. Its conclusion contains both the actual normalized carrier derivative identity and the full weighted k-jet bound. Step 4 checked three independent universes for occurrences, labels and model. It takes the original occurrence budget, pushes multiplicities through the label map, imposes the wavelength/phase/jet bounds only on surviving labels, and bounds the derivative of the actual occurrence product by 4H. No extra finite-dimensional or completeness assumptions occur.

I parsed all five transitive axiom outputs in the actual raw logs. The public normalized_carrier_fderiv_and_jet_bound appeared twice. integerCarrierProductReplay, integerCarrierFourReplay and treeCarrierOriginalBudgetReplay each appeared once. Every printed list is exactly propext, Classical.choice, Quot.sound.

## Archived scope

The completed manual archive contains the exact 26 inputs, frozen spec, runner, final receipt and five raw logs. All 34 payload files (133891 bytes) exactly match their originals and the archive manifest entries. The remaining file is the 8200-byte snapshot.json, Git d54a8369418250058e6630428325bbbcd9a007f4, SHA-256 a7e3eea69f8c0ac022f4ef85b0cb5d8fb61126be444c91965609ca7dfb199552. There are 35 files total with no unlisted file.

This receipt accepts the stated N02 producer and three anonymous consumers on their frozen inputs. The earlier 5865-byte producer's genuine failed attempt remains separate. J6d (segment), J6e (quadratic) and N01.C2 (scalar-ratio slicing) and their queries lie outside these five commands and still require their own validation. Main publication and fixed-commit readback require separate evidence. The default entry imports Foundations.Target, which defines PrescribedMetricTarget as a proposition. Theorem 1 remains OPEN.
