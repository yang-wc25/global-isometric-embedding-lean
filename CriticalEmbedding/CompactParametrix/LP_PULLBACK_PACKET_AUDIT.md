# Independent prepublication audit of the Hölder pullback theorem

CP23 contributes one theorem, `CriticalEmbedding.CompactParametrix.compMeasurePreserving_holder`, and zero public definitions in two Lean files. For any measure-preserving map from $(\alpha,\mu)$ to $(\beta,\nu)$, pulling a bilinear Hölder evaluation from $L^r(\nu)$ back to $L^r(\mu)$ gives the evaluation of the two pulled-back inputs. The proof pulls the target's almost-everywhere representative equality back along the given map, uses the representative equalities on the source measure, then applies `Lp.ext`. [Producer](LpPullback.lean) · [Frozen interface](LP_PULLBACK_PLAN.md)

The native signature displays six independent type universes, two measurable spaces, a nontrivially normed scalar field, three normed additive commutative groups with their normed-space structures, arbitrary measures, and the single exponent class `HolderTriple p q r`. The remaining inputs are the measure-preserving map and its proof, a continuous bilinear map, and the two target-measure functions. There is no invertibility, probability, completeness or exponent-at-least-one assumption. The strict consumer and the explicit Lake build each printed exactly one axiom closure for the named theorem, containing `propext`, `Classical.choice` and `Quot.sound`. [Full type and native axiom output](Logs/LpPullbackChecks-lp_pullback_lake31.log)

## Consumer coverage

| Anonymous example | What was checked |
| --- | --- |
| Complex $L^2$ operator | Equality of the two composites of continuous linear maps for multiplication by an arbitrary $L^\infty$ symbol and pullback on $L^2$. |
| Two fair coins | Projection onto the first coordinate preserves the fair-product measure and is noninjective. The two distinct inputs in the proof have the same first coordinate and both have mass $1/4$. The product of arbitrary input $L^2$ functions pulls back in $L^1$. |
| Vector-valued output | The scalar action on $\mathbb R^2$ satisfies the equality for exponents $(\infty,1/2,1/2)$ under arbitrary measure-preserving maps. |
| Zero measures | A constant map from `Bool` to `Unit` preserves the two zero measures and satisfies the same Hölder identity. |

The consumer has two private helpers, one for the measure and one for the projection's measure-preservation proof. Writing the measure explicitly as the sum of two half-weighted Dirac measures gives the same two singleton masses as the Bernoulli definition at $p=1/2$. I compared the complete four example blocks, including their proofs, across the original and repaired sources. Their respective 620, 620, 561 and 562 bytes are unchanged. The full signature and axiom commands are also unchanged. [Consumer](LpPullbackChecks.lean) · [Import repair and measure calculation](LP_PULLBACK_CONSUMER_IMPORT_REPAIR.md)

## Observed builds

| Run | Exit | Time | Observed outcome |
| --- | ---: | ---: | --- |
| 29 | 124 | 29.034 s | Lake built the producer in 2.1 s and reached cold probability dependencies before the lease expired. |
| 30 | 124 | 29.031 s | Further Mathlib dependencies built before the second lease expired. The consumer and both standalone checks had yet to run. |
| 31 | 0 | 9.197 s | The named consumer built after the import repair. The public target and project entry built, and Lake completed 3,030 jobs. |
| 31, standalone producer | 0 | 2.137 s | Direct Lean invocation with warnings as errors on the production source. |
| 31, standalone consumer | 0 | 2.629 s | Direct Lean invocation with warnings as errors on all four examples and both native queries. |

For all three attempts I compared both frozen source texts with their receipt hashes, checked the five control-file hashes and verified the four project hashes before and after each run. The same producer, SHA-256 `fb23f1b57bc112684ff89ae3740d5124203802fcbfd2e4e5e75636d60a9eabaf`, was used throughout. The original consumer SHA-256 was `3dc8e73def48b558bc65c1a0b858de4a087db626480be1451bc8f6117c678732`, and the final one was `6d9f5c4cace5ca24a4d040d4f35e4ed995922f4d71c60d17236fe25adc9acef9`. Run 31 had seven pre-existing module-format warnings, five in the upstream induced-metric module and two in the target module. Neither CP23 file emitted a warning. I independently recomputed the raw log and receipt hashes in the verification record, whose SHA-256 is `d3b2a700127e47d1602e0ea5b708727df393a0b5c1130f5780605fda958698f5`. [Run 29](Logs/selected-lake-lp_pullback_lake29.log) · [Run 30](Logs/selected-lake-lp_pullback_lake30.log) · [Run 31](Logs/selected-lake-lp_pullback_lake31.log) · [Standalone producer](Logs/LpPullback-lp_pullback_lake31.log) · [Verification record](LP_PULLBACK_VERIFICATION.json)

## Evidence and mathematical scope

The accompanying signed-pencil review distinguishes a genuinely twisted spectral bundle from a coordinate projector and checks the real sheet's one-dimension margin. The order-of-derivatives review tracks the requirements of the actual fixed-sample correction. Both are mathematical reviews and add zero Lean declarations. The sphere handoff distinguishes B04's published sphere operators from the independently dated verification of its K9 coefficient operators. Identification of their concrete Hardy actions remains a separate obligation. The earlier target-signature metadata commit `f79769193c5c463d05a70005abec69f3177dd229` passed exact eight-file readback and comparison. That event concerned the previous metadata packet. At this prepublication checkpoint CP23 still awaits its own immutable source readback and downloaded-source rebuild. Theorem 1 remains open. [Signed pencils](SIGNED_PENCIL_DIMENSION_AUDIT.md) · [Derivative orders](SCHWARTZ_ORDER_AUDIT.md) · [Sphere handoff](LP_PULLBACK_CONSUMER_HANDOFF.md) · [Earlier metadata readback](READBACK_TARGET_SIGNATURE.json)
