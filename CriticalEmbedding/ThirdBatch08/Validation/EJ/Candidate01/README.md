# E.J implementation candidate 01

Status: **IMPLEMENTED_UNCOMPILED**. No Lean, Lake, type query or axiom query in this directory has been executed. The unique public declaration remains `column_jet_numerator_eq_det_cube_mul`; the second source is exactly one anonymous physical consumer.

Phase one was published at `92a114fe13bce8a33c1e6b391682ba8615ec89b2`. The original complete root and independent post-readbacks, and the published Issue notice, are in `PHASE1_POST.json`. Implementation was authorized only after both actual fixed-commit readbacks.

## Exact sources and head preservation

The 1952-byte producer inserts a 1385-byte body at byte 530 of the published 567-byte specification. The 1753-byte consumer inserts a 635-byte body at byte 1081 of the published 1118-byte specification. Removing the recorded insertion reproduces each complete frozen head. `PRODUCER_EDIT.json`, `CONSUMER_EDIT.json`, and the independent source review preserve these identities.

The producer proves the determinant-cube transformation of the unnormalised jet numerator from four actual `HasDerivAt` hypotheses, continuity of the real determinant function at the base point, and one common ambient neighbourhood equality. It does not require the determinant or original scalar denominator to be nonzero. The slope identity multiplies both sides by the same formal inverse; it does not cancel that inverse. No derivative of the frame change is assumed.

The anonymous consumer uses the same actual `X,F,A`, the actual E column-change theorem, ambient regularity on a common neighbourhood, and the four raw scalar derivatives. Its nonvanishing equivalence uses the actual nonzero determinant at the base point. It adds no global orientation choice or caller hypothesis.

## Queries and their limits

V1 and V2 are both unexecuted preparations. V1 is retained as source history; there was no runtime failure. V2 adds an explicit finite `pp.maxSteps=1000000` and `pp.deepTerms=true` to the full signature printer, because the pinned Lean implementation makes `pp.maxSteps=0` an immediate cutoff. No recursion-depth option is changed.

The producer query contains the exact frozen type as an explicit typed witness. The consumer query gives the exact same anonymous proof a private name only in the test copy; removing its recorded query block and reversing the unique name substitution restores the 1753-byte consumer exactly. That test copy prints its own axioms. `QUERY_EDITS.json` records both reversible edits.

Actual validation must first accept the existing D, BCD, J1 and E prerequisites in their recorded serial dependency order. It must compile the canonical producer and anonymous consumer, execute the exact typed queries, reject any truncated or omitted printout, inspect each actual axiom set as a subset of `{propext, Classical.choice, Quot.sound}`, and run the required explicit and default Lake gates. Source review is not any of those results. Cache recovery has not discharged these obligations.

`GAUSSIAN_MEASURE_REVIEW.txt` is the original independent review of the separate source-only handoff `../../../GAUSSIAN_MEASURE_REUSE.md`. Its author independently confirmed the exact 1117-byte original after workspace recovery. It creates no new mathematical claim or Lean declaration.
