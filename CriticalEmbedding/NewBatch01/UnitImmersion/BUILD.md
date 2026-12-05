# The actual Gram-unit split immersion: verification scope

The two production sources are Gram.lean and MixedStress.lean. All.lean
imports those two files and Checks.lean asks for their exact two public
declarations. These are consumer results about the actual angular covectors;
the prescribed-metric embedding theorem remains open.

## Executed author evidence

Gram.lean has passed a real strict source compilation and its one exact
kernel query. The query returned only propext, Classical.choice and
Quot.sound. Its receipt is Logs/gram-immersion-receipt.json, SHA256
`b7f8a656bb93b0a9baacf1d5f499cc23310f62e6a8d738fa023fbdb1eaf9eae2`.
The first elaboration error in the square-root composition was fixed by
specifying the actual function to comp_of_eq. It did not change a premise.

MixedStress.lean has now passed a real strict source compilation in
6.402 seconds and its one exact kernel query. That query returned precisely
the same three standard axioms. The frozen source SHA256 is
`3e33fd42ee7114323fa9ae5c975c94be9029b456300c34e55cf1af6749e17edf`;
the receipt is Logs/unit-immersed-mixed-stress-receipt.json, SHA256
`976e28ba3ee1143c63f21eaa9ce910f14e248ddb6636aab6376441811714e208`.
The first attempt was blocked before the body by a missing module-system
companion in the private object prefix. Companions from the same source
producer were restored and the successful retry kept the original source
unchanged. The failed import attempt remains archived.

The two source and two aggregate entrypoint hashes are fixed in Exports.json.
Independent fresh-source verification compiled both sources and ran both
exact declarations in a 12.285-second batch, all exit 0. Its five original
files are in Logs/independent/ and its query SHA256 is
`022035072298ce23779e191cc2fde6fbd8d4490e55f357f4d11ed1c4bf68cac6`.
The complete independent review is Audit.md.

## Canonical gates actually executed

| Gate | Result | Elapsed seconds | Raw SHA256 |
|---|---|---:|---|
| Explicit All and Checks | exit 0; 2943 jobs | 16.588550 | `60b8e1e7a7bd019249723441bf4ceba8c5a9d22a2f11c035b3bd3315b8d61ea4` |
| Default lake build | exit 0; 2608 jobs | 2.206906 | `8f32fc554b263b887c53f6e50de33b102525c29f70ed0e2699d4949c9b23bc07` |
| Fresh strict two-name query | exit 0; both exact queries | 2.863108 | `5073506427b7b76ad285c7862da6034cda32fd5b31a1f0166e33a1e15b664c52` |

The actual receipt is ../Logs/lake-unit-immersion-01/receipt.json, SHA256
`aa94a285ce4058132abcdf63effbe7cf8af99b903fb9e3c9f54ef42cf0eaaa39`.
All 77 recorded source/configuration inputs were unchanged. Both names in
the aggregate and fresh native queries have precisely the standard three
axioms. Existing upstream module-format notices in the default build are
preserved in its raw log. The later exact synchronization of 188 B04/B05/B06
published blobs at c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3 intersects none
of these 77 inputs; its receipt is in Logs/main-sync-c84f8c41.json.

## One host and one guard

The first result constructs the actual radial map and the ambient readout
by division by its first projective coordinate. That coordinate is nonzero
at each normalized image point. The ambient readout is analytic there,
its composition with the normalized chart is locally the identity, and
the derivative identity gives injectivity. The unit equation, original
mixed-stress kernel and quadratic scaling all use the supplied positive
Gram form.

The second result takes the AH13 mixed-stress host only once. It applies
the first result and AH11's pointwise and compact-guard operations to that
same host. The raw finite jet menu is kept explicitly raw; it is not a
claim about derivatives of the normalized readings. The normalization
changes the sublevel coefficient and cutoff but keeps the same exponent,
same model measure and same closed ball.

UnitMeasure, GramFamily, FamilySublevel and all later source scopes are excluded
from this packet. The preceding b07dac26 packet's complete 55-file readback
receipt is included as ../Logs/publication-b07dac26.json.
