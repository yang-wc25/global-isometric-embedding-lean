# B10: complementary bundle and polynomial bridges

This is **new batch window 10**, independent of the original Endpoint window.
Startup main: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
Only `CriticalEmbedding/NewBatch10/` is owned here. The public DAG is not frozen;
this fine graph refines Reference `R02.e` / `L29` without changing its ownership.

## Claim history

The initial [claim 7440971080](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440971080)
overlapped B02's earlier omitted-point and orthogonal-cancellation claim.
After reading its complete source and registration, B10 withdrew those nodes in
comments 7441110350 and
[authoritative scope 7441122911](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441122911).
The exploratory `PuncturedSphereTransport`, `OmittedSpherePoint`, `ComplementFrame`
and `StableCancellation` drafts are excluded from publication. B02 owns the omitted
point, smooth orthogonal coordinates, double cancellation and orthogonal tangent
consumer. B10 consumes its API and handles the non-isometric stable input.

## Source and reuse

The fixed manuscript is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, especially lines 162–174.
Its full stable splitting is `((TM × auxiliary) × ℝ²) ≃ M × ℝ^(2*n+1)`.
The manuscript chooses isometric coordinates before cancelling lines. This packet
starts from an ordinary linear trivialization, orthonormalizes the two named
columns and projects the actual tangent summand. Transversality preserves
injectivity, but projection need not preserve the original Gram form.

Existing Lake pins: Lean 4.35.0, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, global-embedding-lean
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No Lake entry or dependency changes.
Mathlib supplies actual projections, linear maps, smooth norm away from zero,
rank-one operator calculus and smooth bundle total spaces. The local Janet–Cartan
and SphereEversion inventory in `REUSE.md` was reviewed; neither supplies the
global stable splitting or prescribed-metric theorem. In the pinned parallelization
export, `Paper.IsParallelizable` assumes a full tangent frame. It is not an
unconditional stable-splitting theorem for arbitrary closed manifolds.

## Fine DAG fixed before implementation

| Node | Dependencies | Concrete output and module |
|---|---|---|
| T5a | Mathlib orthogonal projection | `TransverseComplement`: actual `P_u(v)=v-⟨u,v⟩u`, kernel, range, idempotence and smooth operator field. |
| T5b | T5a; transverse injective linear map | Projection preserves injectivity; a full transverse complement projects onto `u⊥`, giving `projectedStableEquiv`. |
| T5c | T5a; orthonormal pair | `TwoNormalProjection`: `Q=P_b∘P_a`, precise formula, kernel `ℝa+ℝb`, range `a⊥∩b⊥`, smoothness and transverse injectivity. |
| T5d | T5b; continuous linear stable equivalence | `ProjectedStableInverse`: explicit inverse from the first component of the original inverse, continuity and smooth parameter evaluation. Verified in the core receipt. |
| T5e | T5c/d; the same full two-line splitting | `TwoProjectedStableEquiv`: the entire left factor is equivalent to the common perpendicular, with forward map `Q∘e(·,0)` and inverse `(e⁻¹·).fst`. Registered in comment 7441365091; eight declarations have strict exit 0 and are published in `7181940`. |
| T6a | smooth norm off zero and scalar inverse | `SmoothTwoFrame`: normalize the first column, subtract its component from the second and normalize the nonzero residual. |
| T6b | T6a; pointwise independence | The same output fields are smooth and orthonormal, and span the original two-column plane at every point. |
| T7a | linear equivalence and summand inclusions | `StableSplitAlgebra`: extract tangent map and columns from one `e`; prove joint injectivity, column independence and transversality. |
| T7b | T5c, T6b, T7a; tangent total-space smoothness | `ObliqueTangentProjection`: same smooth orthonormal fields and `A'_x=Q_x∘A_x`, total-space smoothness, fiber injectivity and orthogonality. |
| T7c | T7a–b; zero section and product slices | `StableTrivializationInput`: the one smooth restriction `(x,v,s,t)↦e_x((v,0),(s,t))` supplies all inputs. The auxiliary fiber varies with `x`. |
| T7d | smooth product-bundle total spaces; T7c | `StableBundleRestriction`: derive restricted smoothness from the genuine full stable bundle's smooth forward map, without a global tangent chart. Verified in the core receipt. |
| T7e | T7b/c; B02 critical tangent cancellation | `ObliqueTangentCancellation`: for compact `M`, `2≤n` and ambient `E(2*n+1)`, obtain `D_x=(c.synthesis x).adjoint∘Q_x∘A_x` into exactly `E(2*n-1)`. B02 is published at `39fa74c5`; the three consumer endpoints and same-witness Gram regression have strict exit 0 and are published in `7181940`. |
| T7f | T5e; B02 coordinates; original Phase1 frame criterion and bundle inverse | `SmoothBundleTrivialization` derives both smooth directions from full forward evaluation. `StableBundleCancellation` composes the actual whole-left-factor equivalence with the same synthesis coordinates, yielding a base-preserving diffeomorphism of the full `TM ⊕ U` bundle and its explicit inverse. Registered in comment 7441480206; the three generic and nine whole-bundle declarations have strict exit 0. Round 5 verifies all 24 extension names and the 3222-job Lake build. |
| T7g | T7f; the same `e,a,b,c,d`; B02 tangent analysis | `TangentStableCompatibility` identifies the whole map restricted to `(v,0)`, proves that its inverse recovers `(v,0)`, and characterizes the tangent image by the zero auxiliary coordinate in the original inverse. Registered in comment 7442151066 after fixing `TangentCompatibilityPlan.md`; five declarations passed strict elaboration, all five standard-only axiom queries and the explicit 3218-job Lake build in restriction round 3. |
| T8a–c | Original `GraphSeed` and Phase1 literal normal prebundle; given intrinsic stabilized sections | `StabilizedNormalColumns` and `StabilizedNormalSections` transport the same given sections of `νᵢ ⊕ ℝ` to actual normal columns of `graphLeft ∘ i`. The plan and eight public signatures were frozen before implementation and registered in comment 7443222651. All eight passed strict source checks, eight exact standard-only native axiom queries and the explicit 3004-job Lake build in stabilized-normal round 5. The earlier four failures remain archived; this is a separate scope from T7g's five checks. |
| T9a | Original Correction tensor-mode independence and cumulative cutoff span; Mathlib monomial basis | `HermiteWickCoordinates`: `hermiteWickEquiv` gives actual complex-linear equivalence from ordinary symbolic monomials to product-factorial-scaled Hermite modes. No matrix parameter. |
| T9b | T9a and basis evaluation | `hermiteWickEquiv_monomial`: exact `∏√(aᵢ!)` normalization, including the vacuum and an empty coordinate set. |
| T9c | T9b; both existing cutoff spans | `hermiteWickEquiv_mem_restrictTotalDegree_iff`: actual membership in the same total-degree cutoff in both directions. |
| T9d | T9b; original actual creation ladder | `HermiteWickOperators`: `hermiteWickEquiv_X_mul` proves multiplication by a formal coordinate becomes the actual polynomial creation operator. |
| T9e | T9d, the vacuum value and original actual CCR | `pderiv_hermiteWickEquiv`: differentiation commutes with the same equivalence. All five T9 signatures were frozen in `HermiteWickCoordinatesPlan.md` and registered in comment 7443636223; Round 3 passed both strict proof sources, strict Checks with five exact standard-only axiom queries and five complete types, and the explicit 2639-job Lake build. All 14 inputs stayed unchanged. The first two failed attempts remain archived; the five-item Wick scope is separate from T8. |
| T10 | Mathlib actual `bind₁`, `pderiv`, product rule and polynomial induction | The generic chain rule `pderiv_bind₁` over a commutative semiring, finite source indices and arbitrary target indices was registered in comment 7444361655. Substitution-derivative round 2 passed all four gates, one exact native standard-only axiom closure, the complete type, three anonymous examples, and the explicit 2622-job Lake build. All seven inputs stayed unchanged; round 1 remains archived. No matrix/unitary/Gaussian specialization is claimed. Published at `72b57b61356d763029a4da446841def3339f924e` with complete 32-file readback and exact owned tree delta. |
| T11 | Mathlib actual `coeff`, `coeff_X_mul`, `coeff_pderiv`; finite sums and factorial successor | The one literal coefficient identity `factorialCoeffPairing_X_mul` over any commutative semiring was registered in comment 7444832221 before source creation. Factorial-pairing round 3 passed all four gates, one exact standard-only native axiom query, the complete type, two anonymous examples and the explicit 2621-job Lake build. All seven inputs stayed unchanged. The first two failed rounds are archived. Published at `5806c1e8f4349fe4f8ccd2213a8f277131dedc2d` with 35/35 full readbacks. It introduces no pairing definition or positivity claim and leaves the physical Gaussian/unitary representation with original Correction #8. |
| T12 | Mathlib actual `bind₁_monomial`, support expansion, total-degree bounds for sums, products and powers | `totalDegree_bind₁_le`: if every substituted polynomial has degree at most `d`, the actual substituted polynomial has degree at most `P.totalDegree * d`. Source and target index types are arbitrary, with only `CommSemiring R`. The exact plan and comment 7445192398 preceded implementation. Round 2 passed all four gates, the complete type, one exact standard-only native axiom closure, three anonymous examples and the explicit 2617-job Lake build; seven inputs stayed unchanged. Round 1 failed only the first numeric consumer and is preserved. Published at `68fdb24509ff610194b2356d2b1e81c59b97f8b8` with 30/30 full readbacks and exact 30-path tree difference. No unitary transformation or cutoff wrapper is claimed. |
| I1 | Eight separately verified and published scopes; exact 91-name inventory and fixed actual import graph | `PublishedAll` jointly imports seven existing roots, covering 22 B10 and 37 external project modules. `PublishedChecks` contains exactly 91 native axiom queries and 91 full-type queries in that same environment. Plan, manifest and comment 7445791165 preceded source creation. Round 1 passed all four gates (Lake 3281 and 3282 jobs; two strict elaborations), all 91 native closures were exactly the standard three, and all 65 input hashes were unchanged. Both sources introduce zero declarations. The complete raw logs, two snapshots and independent audit distinguish this joint compatibility result from the unresolved global theorem. |
| T13 | Mathlib canonical fiberwise-product topology/charts; the local total-space smoothness criterion and continuous linear projections | Propose `contMDiff_fiberwiseProd_fst` and `contMDiff_fiberwiseProd_snd` for the actual same-base maps, with arbitrary nontrivially normed field and order `k : ℕ∞ω`. The 10206-byte plan (blob `5b082fdca8ab74fb3bdc14221056f8ee15cabb45`) fixes both complete signatures before either source exists. Two fiberwise zero instances are required by the canonical product; no manifold, vector-bundle, finite-dimension or completeness premise is added. One analytic-grade diagonal consumer uses different models and a zero-dimensional second fiber. Independent source and claim reviews found no existing general producer; original L14 retains its immersion-specific splitting and orientations. Registered in Issue comment 7446221202 after the absent-source and complete-type reviews. Round 1 passed the prerequisite build (2490 jobs), both strict sources and the explicit new observer plus default-target build (2610 jobs). Both actual native axiom closures were exactly the standard three, both full types and the single analytic-grade diagonal consumer passed, and all seven source/control inputs remained unchanged. The two theorems form a separate verified scope; the original 91-name I1 common-import scope stays fixed. |
| T14 | Given C¹ vector-bundle atlas; actual section-coordinate germs; ordinary evaluation derivative at zero | Proposed `sectionVerticalDerivativeAtZero_eq` identifies the two maps into the same original fiber for any two atlas trivializations containing the zero. The complete generic header and proof graph are fixed in `SectionZeroDerivativePlan.md` before either Lean source exists. Only local differentiability of the same section and its value zero are required; no fiber norm, finite dimension, complete field, connection or `IsManifold` is added. One anonymous bijectivity consumer is planned. Registered in Issue comment 7446739119 after the 9960-byte plan prefix and absent-source checks. Round 2 passed all four gates (2504/2610 Lake jobs), the unique native standard-only axiom closure, the complete type and the anonymous bijectivity consumer. Seven project/control inputs plus verifier and pinned-entry hashes remained unchanged. Round 1's rewrite failure is preserved. Original Reference retains transverse-section existence, relative orientation and local-index production. |
| T15 | Given C¹ vector-bundle atlas; actual total evaluation at the zero vector; product partial derivatives | Proposed `mvfderiv_bundleMap_apply_at_section_zero` identifies the ambient derivative of `b ↦ J b (s b)` with `J x` applied to the intrinsic derivative in the given chart. The complete generic header and fine DAG are frozen in the 13351-byte `SectionZeroNaturalityPlan.md` (blob `6951388d89efc3181a9b1a7edd6c0efeaa52e5fe`) before either Lean source exists. The actual evaluation is required differentiable only at the zero fiber vector; no Hom-section differentiability, actual-fiber norm, finite dimension, complete field or boundaryless base is assumed. One anonymous injectivity consumer adds only injectivity of `J x`. Original Reference retains transverse-section existence, tubular neighborhoods and intersection theory. Registered in Issue comment 7447131745 before either source was created. Round 2 passed all four gates (2504 prerequisite jobs and 2610 final Lake jobs). Both strict checks exited zero with zero warnings. The sole theorem printed the standard three native axioms, its complete 18-instance type and its anonymous injectivity equivalence passed. Within each round the seven project/control, three verifier/plan and one pinned-entry hashes stayed unchanged. The first producer failure and its four repairs are archived. [Verification and release scope](SECTION_ZERO_NATURALITY_RELEASE.md) |
| T16 | Existing T8 normal-atlas inclusion proof, T15 naturality at a section zero, all 95 previously published names | Registered in Issue comment 7447543429. The eight-byte visibility edit exposes `contMDiff_normalTotalInclusion`, with three caller instances, the same smooth immersion and its pointwise injective derivative. Round 1 passed all four gates, with 3287 and 3285 cached Lake jobs and zero warnings in both strict runs. The new observer printed 96 complete types and 96 exact standard-three native axiom closures and applied T15 to a section of that same immersion's original normal bundle. All six older producer queries also had the standard three axioms. All 73 project/control, four verifier/plan, 53 historical and two pinned-entry inputs retained their hashes. I1 keeps its 91-name scope and T8 its eight-name scope. T16 adds zero new named proofs. Publication would increase the inventory from 95 to 96 public names. [Verification and release scope](NormalInclusionExportRelease.md) |
| T17 | Finite-dimensional injective lower bound; strict two-point approximation; continuity of the actual endpoint derivative; real inner-product estimate | Registered in Issue comment 7447871540 before either source existed. The first round verified exists_local_chord_tangent_coercivity with five caller instances, one positive c and one neighborhood U chosen before both endpoints, and the actual Df(y) in the signed pairing. The anonymous normal-chord consumer also passed. All four gates exited zero (2496 and 2623 cached Lake jobs); both strict runs had zero warnings. The final Lake output has one new observer module-system import warning and seven replayed dependency warnings. Producer and observer each printed exactly the three standard native axioms. Seven source/control, three verifier/plan and eight pinned-entry hashes stayed unchanged. T17 was published at 9751ff9398a77ec7823f7a10d1e911391458afae with 97 public names and 26/26 full file readbacks; the earlier T16 joint scope remains 96. Original L19 retains manifold and push-off assembly. [Verification and release scope](LocalImmersionCoercivityRelease.md) |
| T18 | Published GaugeProduct differential constraint; actual two-slot and fixed-vector evaluation derivatives; exact submodule image/pullback | Registered in Issue comment 7448254876 before either source existed. Round 2 verified range_fderiv_clm_apply_eq_comap with eight real normed-space instances and the exact registered header; one anonymous consumer adds only surjectivity of L_x. The first dependency build supplied all nine absent pinned upstream modules; the first producer attempt failed on local type inference and is archived. One explicit HasFDerivAt intermediate repaired that proof. Round 2 passed all four gates (2838 and 2893 cached Lake jobs), zero warnings in both strict commands, and one complete native type with two exact standard-three axiom reports. Its final 51 warnings comprise four new producer import notices and 47 replayed warnings. Within each round seven source/control, three verifier/plan and fifty pinned-source hashes were unchanged. T17 is published with 97 names; publishing this leaf would yield 98, while T16 joint scope stays 96. Reference retains all geometry and Sard applications. [Actual verification and release](OperatorEvaluationRangeRelease.md) |
| Review | all implemented modules | `Checks`: all public axiom closures, exact Gram error, a genuine oblique example and same-witness consumer. `AUDIT.md` records mathematical boundaries. |

T5 and T6 are independent; T7a is algebraic; T7b joins them; T7c/d produce genuine
inputs; T7e only consumes B02. T7f additionally uses smooth evaluation on the
entire auxiliary summand. T7g restricts that very T7f witness; it never equates
independent existential choices. The second package's individual verification
states are recorded in `EXTENSION_STATUS.md`. In-progress extensions are not
verified nodes or aggregate imports until their actual compiler receipts are recorded.

## Exact outputs and remaining frontiers

All tangent statements use the actual `TangentBundle`. Empty, disconnected and
nonorientable sources are permitted. T5–T7d do not require compactness; B02's
omitted-point consumer does. Neither a global tangent frame nor an isometry of
the original trivialization is a premise. T7c explicitly assumes a stable
equivalence and its smooth restriction; it does not prove their existence.

After T7e, reconstruction is `c.synthesis_x(D_xv)=Q_x(A_xv)` and the Gram equality
is `⟨D_xv,D_xw⟩=⟨Q_xA_xv,Q_xA_xw⟩`. Replacing the right side by the unprojected
Gram is generally false. The independent three-space example changes squared
norm from two to one despite an injective joint stable map.

The B02 HB7 consumer owns the subsequent stable-input-to-immersion and strict-seed
composition under comment 7442018865. Our unimplemented duplicate proposal is
marked superseded in `SeedConsumerPlan.md`; no competing consumer is introduced.

The normal-bundle Euler argument, zero cancellation and stable-splitting existence
in manuscript lines 95–166 remain with original Reference. Integrating the formal
injection in lines 176–215 is a separate obligation; `a-n≥2` requires `3≤n` when
`a=2*n-1`. This packet does not prove Theorem 1 or `Reference.Draft.horizontalStart`.
The public root at startup imports only the prescribed-metric proposition's definition.

## Original Correction ownership and the Wick support leaf

A fresh check of the original Q01.04f blueprint and B08 comment 7440952697 corrected the initial read-only impression that the general complex-unitary representation was unclaimed. It belongs to original #8. T9 supplies only a fixed basis change with no unitary parameter, spectral choice, Gaussian norm, chirp, or right inverse. No competing implementation of Q01.04f is registered here. The all-page claim review and immutable source inventory are described in `HermiteWickCoordinatesPlan.md` and `HermiteWickAudit.md`.

The five polynomial declarations reuse original Correction's checked mode span, independence, normalization, ladders and commutation relation. The source and target polynomial types agree, but the interpretation changes: ordinary symbolic multiplication becomes physical creation. Since `W(Xᵢ²)=Xᵢ²−1`, this map is only complex-linear and preserves cumulative degree cutoffs, not ordinary homogeneous subspaces or multiplication. The same `W` occurs in both operator formulas. The full unitary occupation representation and its analytic completion remain original #8's work.

## Verification and publication

Exactly the original three direct B10 workers cover definition/reuse, proof and
audit. No descendants, other teams or scheduled tasks. Actual Lean commands are
serialized using `/workspace/shared/critical-lean-build.lock` and `-j 1` after
the shared resource coordination. Receipts distinguish strict source checks,
explicit new-module `lake build`, and the default target. Failed, interrupted or
exploratory runs are never counted as proof. Axiom checks must contain only the
standard Lean axioms; the exact command, exit code and source hashes are recorded.

Publication uses current main as parent, exact `expected_sha`, `force=false`, only
this prefix, and complete changed-file readback. Public entries, manifests and
other claimed paths are untouched. Publication is a checkpoint, not task completion.
