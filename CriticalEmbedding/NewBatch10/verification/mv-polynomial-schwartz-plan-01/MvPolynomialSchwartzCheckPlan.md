# T28.S1: one actual Schwartz polynomial consumer

Status: phase-one proposal, before any proof body or native execution. This is a proposed anonymous consumer of the existing T28 contract, not a new public theorem or an additional claim on the physical Gaussian inverse. The accepted B10 inventory remains 106 names. T28 itself remains unaccepted pending actual verification.

## Exact scope and contract

The only planned canonical Lean path is `CriticalEmbedding/NewBatch10/MvPolynomialSchwartzChecks.lean`. Its complete no-body source header is the adjacent `schwartz-check-declaration.txt`; the final body will be inserted after that header. It imports the frozen T28 producer and Mathlib's existing Schwartz space module. No new public growth predicate, Schwartz structure, Gaussian state, polynomial realization map, or named wrapper is proposed.

For a fixed complex multivariate polynomial P, real continuous linear coordinate maps z, and an already given complex Schwartz function ψ, the anonymous statement returns one actual Schwartz function φ. It identifies φ pointwise with P(z(x)) ψ(x) and proves the real Fréchet derivative of that same φ at every x. The polynomial partial derivatives in the derivative formula are evaluated at the same z(x), and their coefficient action is on real continuous linear maps.

The source X may be infinite dimensional or incomplete; the finite index type may be empty. No complex normed-space structure on X, holomorphicity of z, nonzero scale, positivity, volume, finite-dimensionality or inner product is added. A fixed physical scale can be incorporated in the actual real linear maps. The same conclusion accommodates coordinates involving conjugation. No bound uniform in P, its degree, the coordinate family, a scale or a material parameter follows from this statement.

## Reuse and the reason for an anonymous integration check

Pinned Mathlib already provides `Function.HasTemperateGrowth.const`, `.add`, `.mul`, `ContinuousLinearMap.hasTemperateGrowth`, the three-case `MvPolynomial.induction_on`, and the corresponding evaluation identities. A local induction in this single consumer supplies the growth certificate; publishing a separate generic wrapper is unnecessary here.

`SchwartzMap.smulLeftCLM` already constructs the product, and `smulLeftCLM_apply_apply` identifies its value when supplied with the growth certificate. This certificate is essential because the definition has a fallback when the multiplier does not have temperate growth. It is not enough to unfold the name and assume the resulting function is the desired product.

T28 supplies the real derivative of P evaluated on these complex-valued coordinates. Each coordinate derivative is its given real continuous linear map. The existing differentiability of ψ and `HasFDerivAt.mul` supply the two product-rule terms. This check tests their combined use with the actual Schwartz object and the pointwise identity; the previously frozen T28 Fin-2 consumer only tests the polynomial derivative.

The audited sources did not contain this combined anonymous consumer. The repository's existing finite-jet handoffs are unrelated and are retained unchanged. Original Correction #8 owns Gaussian/Hermite function realization, Hilbert/Fock completion, occupation-variable unitary conjugation, physical row operators, integration by parts, and all parameter-uniform inverse estimates. ThirdBatch08 owns the standard real Gaussian Schwartz witness. This consumer accepts ψ and does not construct or assume those missing physical identifications.

## Dependency DAG, before implementation

| Node | Exact obligation | Dependencies |
| --- | --- | --- |
| SC0 | Verify the unchanged T28 header, source identity and imported API sources. | T28 phase one; pinned Mathlib |
| SC1 | Each given z i has temperate growth. | ContinuousLinearMap.hasTemperateGrowth |
| SC2 | A local induction on the same P proves the evaluation function has temperate growth. | SC1; MvPolynomial.induction_on; eval_C/map_add/map_mul/eval_X; const/add/mul |
| SC3 | Construct φ with the existing Schwartz multiplier and prove its actual pointwise product formula. | SC2; SchwartzMap.smulLeftCLM and apply_apply |
| SC4 | Apply T28 to the same P and z at each x, using the actual coordinate derivatives. | T28; ContinuousLinearMap.hasFDerivAt |
| SC5 | Differentiate the same product using ψ's actual real derivative. | SC4; SchwartzMap.differentiableAt; HasFDerivAt.mul |
| SC6 | Transport SC5 along the function equality from SC3 to the returned φ. | SC3; SC5; function extensionality/congruence |
| SC7 | Execute strict consumer and independent body/type/axiom checks, then an explicit Lake consumer target. | Accepted T28; unchanged SC0 inputs; SC1–SC6 |

Edges are SC0→SC1/SC4, SC1→SC2→SC3, SC4→SC5, SC3+SC5→SC6, and SC0+SC6→SC7. All growth and product operations are existing APIs, used locally.

## Native and publication discipline

The existing combined-t28-02/session 8794, its source snapshots, helper, freeze file, two old checks and ten planned gates remain unchanged. No new native queue will be started for this proposal. First publish this no-body contract and DAG to main with current expected_sha and force=false, then read the exact committed text back by root and the same independent auditor before authorizing the body.

After the existing T28 run has a real result, repair any actual failure first. Only after T28 acceptance may this check be promoted and executed in the same sequential native workflow. A separate independent file will mechanically replace only the anonymous `example` declaration token with a private theorem name and retain the exact type and proof body, then request the actual complete type and `#print axioms`. Anonymous examples are not retained for a later named axiom query; no such query will be invented. The private audit file is verification input, not a new public API.

All source, command, exit, stdout/stderr, type and native axiom evidence will be preserved. Acceptance requires actual strict exit zero, the intended complete type, only standard Lean axioms, and the explicit new Lake target. An ordinary default build of the repository only checks its configured Target proposition root and is not a proof of Theorem 1. Zero new accepted public names accrue from this anonymous consumer.

Current mathematical restrictions and ownership remain unchanged. Theorem 1 is OPEN.

