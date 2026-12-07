# Scalar twice-flat candidate 02

**UNCOMPILED.** Candidate 02 is 7,807 bytes, Git `39947ad14cd2010e7fe3c719827974dcbdeea0ec`. All four private declaration heads and the first three proofs are byte-identical to candidate 01. The fourth retains its compact-set estimate for every K, every admissible real norm and arbitrary s.

In the last five lines, take Kₙ to be the closed ball of radius n centered at zero. At Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Metric.iUnion_inter_closedBall_nat` identifies the union of s∩Kₙ with s, and `Set.image_iUnion` passes this union through the same f. Each Kₙ is compact. The reverse implication of `measure_iUnion_null_iff`, named `measure_iUnion_null`, applies to the resulting countable union of outer-null images. No measurability of the pieces or images enters. The three definitions are in `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:594`, `Mathlib/Data/Set/Lattice/Image.lean:314` and `Mathlib/MeasureTheory/OuterMeasure/Basic.lean:116–120`.

The sole removed import was `GlobalEmbedding.Paper.AvoidanceCountableLocalNull`. All seven retained imports occur in the 2,813-module T29 source inventory, member `excess-one-sard-audit/t29-cache-readiness.json`, Git `5d178e187f45c3a926fb0466235946e09d648655`. Their compiled artifacts require a separate check in the execution context.

An 808-byte same-file audit tail prints four signatures and their four individual axiom sets. Appending it gives 8,615 bytes, Git `a26e5b332db13ec7ae4c3488ed7d1288ef057fa6`. A fixed basename `ScalarTwiceFlatAudit.lean` at the module root fixes the four internal subject names. The eventual record must retain complete raw types, per-subject axiom lists and strict diagnostics. These files contain zero public declarations and no run results.
