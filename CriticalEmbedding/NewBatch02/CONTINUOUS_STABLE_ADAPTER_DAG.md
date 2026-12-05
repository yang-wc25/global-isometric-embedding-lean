# B02 consumers of continuous and stable formal data

This graph is fixed before the HB6/HB7 consumer implementations. The claim is
Issue #1, comment 7442018865. These are additions in `NewBatch02` only. They
leave the original Reference L24–L35 constructions, B05's smoothing and
transport producers, and B10's nonorthogonal cancellation producers with
their current owners. At registration, the required B05/B10 new production
modules were not yet published. No consumer is publishable until its exact
imports are available on main and its actual validation gates pass.

## Frozen mathematical interfaces

Use the manuscript model `E n = EuclideanSpace ℝ (Fin n)` and its actual
tangent bundle. All source manifolds below are compact, Hausdorff and smooth,
charted over this model. No connectedness, orientability or nonemptiness is
assumed. All displayed evaluation regularity is with the actual total-space
topology or manifold structure, not a product chosen by a global frame.

| Node | Inputs and output | Dependencies | File and owner |
| --- | --- | --- | --- |
| HB6a | Given `A : ∀ x, TangentSpace 𝓘(ℝ,E n) x →L[ℝ] E q`, continuity of `fun z : TangentBundle 𝓘(ℝ,E n) M => A z.proj z.2`, and injectivity of every `A x`, obtain a smooth Hom section `T` with every `T x` injective. The producer is B05's existing positive-pairing selector; this node only supplies the actual tangent/trivial-target bundle arguments. | `NewBatch05.exists_smooth_positive_bundle_monomorphism` | `ContinuousImmersionAdapter.lean` / reuse_bridge |
| HB6b | Under `n < q`, obtain an actual smooth `u : M → E q` with injective `mfderiv` at every point from the same continuous input as HB6a. Evaluate the same `T` on the tangent-bundle identity and apply HB3. | HB6a; actual `ContMDiff.clm_bundle_apply`; HB3 | Same file / reuse_bridge |
| HB7a | For `2 ≤ n`, give two smooth columns `s₁,s₂ : M → E (2*n+1)`, a smooth tangent evaluation `A`, and actual pointwise injectivity of `(v,t₁,t₂) ↦ A x v + t₁ • s₁ x + t₂ • s₂ x`. Return an actual smooth immersion into `E (2*n-1)`. No orthogonality, unit-length condition, auxiliary bundle or identity `A=db` is an input. | `NewBatch10.exists_critical_oblique_tangent_cancellation`; HB3 | `StableImmersionAdapter.lean` / proof |
| HB7b | For `2 ≤ n`, give the same actual fiberwise stable equivalence `e : ∀ x, ((TangentSpace 𝓘(ℝ,E n) x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E (2*n+1)` and smoothness of B10's actual `stableTangentRestriction e`. Return an actual smooth immersion into `E (2*n-1)`. Only the algebraic additive/module structures needed by B10 are imposed on `U`; no smooth full inverse or global frame is added. | `NewBatch10.exists_critical_tangent_injection_of_stable_trivialization`; HB3 | Same file / proof |
| HB7c | For `7 ≤ n` and an independent `Reference.Draft.Metric n M`, either HB7a or HB7b input produces the exact HB5 strictly short critical embedding conclusion: smooth closed embedding, injective actual differential, quarter-metric reserve, and the two height margins with common constants and the supplied metric's intrinsic distance. | Same B10 outputs; HB5 | Same file / proof |
| HB6/HB7 review | Check source topology, exact same intermediate `T`/`D`, retained dimension and compactness hypotheses, all explicit public declarations and axioms, and absence of a claim that `du=A` or that the initial Gram is retained. | Actual successful consumers and receipts | `Checks/FormalInputAdapterAxioms.lean` and continuation audit / independent_audit |

For HB6 the pointwise norm used to state continuous linearity is compatible
with the actual tangent-fiber topology; it is not a trivialization of the
tangent bundle. B05 performs the general smoothing proof. B02 must not
reprove that producer, the continuous-to-Hom criterion, its positive-pairing
criterion or the inverse theorem.

For HB7 each occurrence of the B10 output must use one actual `D` together
with its own smoothness and injectivity evidence. Replacing it by an
unrelated field or by the derivative of the original input would change the
statement. The new immersion is allowed to have a different differential
and a different Gram form. The independent metric is handled by the existing
reference scaling and seed construction.

## Open producers and publication order

### HB8: continuous joint stable input

After checking all 193 claim comments through 7442090430, HB8 is registered
in Issue #1 comment 7442133515
as a further consumer, not a replacement for either B05 or B10. Its graph
and signatures are fixed here before implementation.

Let `P = ℝ × ℝ`, `V = E (2*n+1)`, and let `W` be the actual vector bundle
`(TangentSpace 𝓘(ℝ,E n) : M → Type _) ×ᵇ Bundle.Trivial M P`, with model
fiber `E n × P` and its existing smooth bundle structure.

| Node | Exact input and output | Reuse boundary |
| --- | --- | --- |
| HB8a | Give `J : ∀ x, (TangentSpace 𝓘(ℝ,E n) x × P) →L[ℝ] V`, continuity of `fun z : TotalSpace (E n × P) W => J z.proj z.2`, and injectivity of each `J x`. B05 yields one smooth Hom section `T` with each fiber injective. Define `A x v = T x (v,0)`, `s₁ x = T x (0,(1,0))`, `s₂ x = T x (0,(0,1))`; prove their actual smoothness and that the existing `NewBatch10.jointStableMap` for these values is that same `T x`. | Use B05's general selector and Mathlib/B10 bundle evaluation and product inclusions. Use linear coprod identities; do not repeat transverse projection or cancellation. |
| HB8b | For `2 ≤ n`, use HB8a and HB7 to return an actual immersion into `E (2*n-1)`. For `7 ≤ n` and independent `g`, return the complete HB5 seed conclusion with the same metric-distance and height-margin semantics. | HB7's actual consumers; no change to the original nonholonomic field is claimed to be holonomic. |
| HB8c | Alternatively give the same algebraic stable equivalence `e` as HB7b but only `Continuous (NewBatch10.stableTangentRestriction e)`. Restrict to the auxiliary coordinate zero to obtain HB8a's `J` on the actual direct-sum total space, and inherit its fiberwise injectivity. | The auxiliary `U` has only the algebraic structures in HB7b. `FiberBundle.Prod.isInducing_diag` and the trivial-bundle product homeomorphism compare the actual direct-sum and product total spaces. No smooth structure on `U` or smooth full inverse is added. |

The file is `ContinuousStableImmersionAdapter.lean`, owned by reuse_bridge;
proof assists with exact reuse and independent_audit reviews the same-map
identities and topology. Only the root may compile or publish it. An
injective `T` is not a fiber equivalence, so B10's equivalence-only splitting
theorem cannot be applied to it. Continuity alone is not used to infer an
omitted direction on a sphere. The B05 smoothing step must occur before
the dimension-dependent smooth cancellation.

The existence of the continuous tangent injection in HB6 and of the stable
data in HB7 is still an upstream obligation. These consumers do not prove
the two normal-field construction, the stable trivialization of arbitrary
closed manifolds, the original finite-corrugation route, metric correction,
or the main prescribed-metric embedding theorem. The threshold `7` belongs
only to the existing reference seed's coordinate inventory.

The first HB1–HB5 adapter package has separate verification and publication.
HB6–HB8 remain excluded from that package's source and axiom counts. Exact
upstream commits/blobs, actual strict and Lake exits, and complete axiom
queries must be recorded before a later publication. Only the root compiles
under the shared lock and publishes by latest-main `expected_sha`,
`force=false`, followed by full content readback.
