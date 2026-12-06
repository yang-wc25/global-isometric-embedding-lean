# C1 continuation: one raw parameter over the entire material chart

`ae_uniqueShortNull_on_chart` is now a native-verified theorem in `CommonShortNull.lean`. Its declaration header agrees byte-for-byte with the interface at `dd24510992004554d6ee579f8712a73d3d8a8e8e`. The two imports, given matrix family, actual subtable derivative hypotheses and all universal quantifiers are unchanged.

For almost every q in the same Euclidean parameter measure, every point of the supplied open material chart satisfies `UniqueShortNull`. The proof excludes the projection of the rank-loss-two locus separately for each genuine column set, then takes the finite conull intersection before considering any material point. It never replaces separate existences by an unsupported common existence.

## Actual native acceptance

- Author direct Lean with `-j1 -DwarningAsError=true`: exit 0; the source prints the three standard axioms.
- Author explicit Lake target: exit 0, 3128 jobs reported.
- Independent exact-type and boundary `CommonShortNullChecks`: strict exit 0 and explicit Lake exit 0, 3129 jobs.
- Independent fresh process: actual fully expanded signature and `#print axioms`, exit 0, exactly `propext`, `Classical.choice`, `Quot.sound`.
- Three consumer checks retain the complete frozen header, zero short-support budget, and selection of one q in an arbitrary region of nonzero outer volume.

The two original proof modules containing the five theorems, and `Checks.lean`, retain their published hashes. Their actual immutable download was also recompiled in an independent output prefix after dd245109, followed by fresh signatures and axiom lists; all final exits are zero. The first prefix-layout failure is retained as an environment attempt. No previously unrelated repository module or root endpoint proof is claimed here. The recorded default `lake build` still checks the Target proposition alone.

## Two verified applications, with no new public theorem names

`Verification/C1/Consumers/ActualGlobalFirstsChecks.lean.txt` contains two private helpers and one anonymous consumer. It starts with the same finite atlas A, raw coordinates, base scalar fields and injective labels of truly independent scalar slots. Existing original #4 theorems supply joint smoothness and actual fixed-material parameter submersions. The finite center set yields one conull set of q before selecting any material point. Evaluating the intrinsic covector relation on the inverse chart derivative of each model basis vector gives the actual chart null. Its final type assumes neither hchart nor hP nor hsub. For the same actual affine fields at every point of M, it states that any two nonzero short null relations are proportional. A direct strict Lean run returned exit 0 without diagnostics.

`Verification/C1/Consumers/ShortFactorConsumer.lean.txt` directly calls the original `Funded.exists_short_factor_of_null`. From `UniqueShortNull P d` and one actual support S with `S.card ≤ d`, the existing Mathlib `finrank_le_one_iff` supplies its supported-kernel dimension input. The conclusion preserves both nonzero factors, the same P/D/S, and the original symmetric product. Its first strict run returned exit 0 without diagnostics. No new K3 wrapper, spectral decomposition or factorization theorem was added.

The second consumer cannot infer a dimension bound on an arbitrary union of two d-sized supports. Such a union needs the actual 2d-column rank test, or separate factors followed by projective uniqueness. The review records an explicit counterexample to that false shortcut. The global first-field consumer likewise does not treat common-register characters or u+v as distinct independent slots.

## Further interface, without implementation in this checkpoint

`AffineReadingSubmersionPlan.md` and `affine-reading-declaration.txt` freeze TB03.C2, a single actual parameter-derivative bridge for a fixed full-row-rank real reading matrix. Its proof body and native verification are still pending. Actual numerical row ranks, moving weights, cutoff strata, fixed-plane incidence and the complete shared field election remain with the original owners. This checkpoint proves no prescribed-metric embedding theorem.
