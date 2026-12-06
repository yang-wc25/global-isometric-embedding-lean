# Independent acceptance record for T8-A

The arithmetic producer applies to the actual real set of ratios in [−R,R] failing the manuscript’s nonstrict floor for at least one positive denominator and one integer numerator. The Borel property holds for any real ε. Its outer length for 0≤ε≤1 is at most 4(2R+3)ε. The public definition and the two theorem signatures were checked against the frozen PHASE1 declaration block. The source and its independent consumers introduce no custom axiom, sorry, admit, unsafe declaration or native_decide.

## Native checks and theorem content

The final producer source SHA256 is 684b4fb53158dbf5905d49965c00b6c27cc98f6b541e29a7dc0347949fb28bf5. Its producer-04 native run, using lean -j1 -DwarningAsError=true on Lean 4.35.0 at eb6cafb7290e8bd5f2937522d8d804f58f02bafc, exited 0. The pinned Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. The independently authored file imports this producer and has five anonymous consumers:

1. The set is empty at ε=0.
2. For R=0 and ε>0 the set equals the singleton {0}.
3. At R=1 and ε=1/10, the negative rational −1/2 belongs, witnessed by denominator 2 and numerator −1.
4. For a measurable ratio map ρ and an explicit upper bound on its actual pushed-forward measure, the same source preimage satisfies the claimed scaled bound.
5. There exists one r∈[1/2,1] satisfying the ε=1/100 floor for all positive j and all integer i simultaneously. The proof compares the subinterval's length 1/2 with the bad set's upper bound 1/5.

The corrected checks-01 run exited 0 on source 65b1d3964be4f182e4324b1257b18659bb0c16630fca0084419aa00082e432bf. Its log SHA256 is 4cae156544beb081cedd3e359fb8dbfac00db2cbc0d08e9324ae2a525bca44b0. The actual three transitive reports each listed exactly propext, Classical.choice and Quot.sound, for boundedRatioBadSet, measurableSet_boundedRatioBadSet and volume_boundedRatioBadSet_le respectively. A successful query is evidence only for the declaration printed.

## Attempts, warnings and scope

* cache-diophantine-01 and -02 recorded a busy lock before starting a cache subprocess. download-only exited 0; cache-diophantine-03 decompressed 117 already-downloaded artifacts and exited 0.
* producer-01 exited 1 on the missing NNReal.olean in the first Mathlib root. producer-02 and producer-03 exited 1 on strict tactic/linter diagnostics; the final producer removed the redundant tactics.
* producer-04's first independent-checks subcommand exited 1 on the coercion of the upper endpoint 1. The corrected checks-01 source added the cast simplification and passed separately.
* lake-A-01 exited 134 before building targets because the isolated process could not read /dev/urandom. Adding a narrow device bind fixed this; the device probe exited 0. The prior failure and its log were preserved.
* lake-A-02 built the two explicit module targets, exiting 0 with 2604 jobs and unchanged source hashes, package revisions and configuration hashes. Its log has two warnings from the independent file importing Mathlib modules without a module header. The three standard axiom reports were observed again.
* lake-default-01 exited 0 with 2608 jobs for the original public root, using the unmodified root Lake config and manifest. Its seven package-boundary warnings refer to GlobalEmbedding/Paper/InducedMetric.lean (five) and CriticalEmbedding/Foundations/Target.lean (two). They are distinct from the two warnings on the independent file. The default entry imports Foundations.Target, and does not import T8-A or prove the endpoint. The actual command, separate read-only dependency setup and pre/post hashes are in the recorded attempts.

## Final tested revision

Adding the module header and one blank line to the independent source gave SHA256 f4f4a43ffb9c5c9dcbac4a7a41bbd08c9a3be3e28c1148894cb2a3a9cf136932. The final checks-02 strict native run exited 0. Its source still matched the frozen snapshot and its stdout repeated the same three standard axiom reports with log SHA256 4cae156544beb081cedd3e359fb8dbfac00db2cbc0d08e9324ae2a525bca44b0. The final explicit lake-A-03 run exited 0 with 2604 jobs, rebuilding the independent module, and its output had no warnings. Its stdout SHA256 was 7c28363476baa986f33b2467e7c6a7e853f74e1c62ee10ffaea37c0b41093ac5. I checked both final receipts and the actual logs. The root and package hashes remained unchanged in the final explicit run. The producer and the default entry were unchanged by the two-line consumer edit.

The independent verdict is acceptance of T8-A as an arithmetic support leaf on these final local source hashes. Its publication and post-publication readback are separate. T8-B, the actual geometric sampling and the global theorem require separate evidence.
