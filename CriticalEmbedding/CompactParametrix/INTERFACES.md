# Frozen local signatures

Namespace: `CriticalEmbedding.CompactParametrix`.

## Current publication boundary (2026-12-05 16:24 UTC)

Issue 1 [comment 7441241780](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441241780) contracts publication after detecting concurrent original-window-6 implementations. CP1, CP2a, CP2b, CP3 and CP10 remain independently reusable public one-sided endpoints. CP4–CP9 and CP11 are locally verified independent audit work and are withheld from the publication tree; the original `SignedPencils/P02` owner supplies those shared production endpoints. Historical signature decisions below are retained to make this contraction explicit. They are not new claims on original-owner work.

## CP12 algebraic bridge: frozen before implementation

These signatures and file boundaries were agreed by the definition and proof agents, then fixed by the coordinator at 2026-12-05 16:25 UTC. This is a local refinement of the already registered CP12 claim, not a change to the global graph or theorem endpoint.

Common context: `{K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]`, `T : E →ₗ[K] F`, `p : Module.End K E`, `q : Module.End K F`, `hcomm : q.comp T = T.comp p`.

Definitions owned by reuse_bridge in `ProjectedMaps.lean`:

- `rangeRestriction T p q hcomm : p.range →ₗ[K] q.range`, the actual restriction of T; its underlying value is T x.
- `kernelProjection T p q hcomm : Module.End K T.ker`, built from `p.restrict`; its underlying value is p x.
- `quotientProjection T p q hcomm : Module.End K (F ⧸ T.range)`, built from `T.range.mapQ T.range q`; on a quotient representative y it returns the class of q y.
- `projectedKernelEquiv T p q hcomm (hp : IsIdempotentElem p) : (rangeRestriction T p q hcomm).ker ≃ₗ[K] (kernelProjection T p q hcomm).range`. The underlying E coordinate is preserved. Neither idempotency of q nor topology is required here.

Proof interfaces owned by proof in `ProjectedCokernel.lean`, importing only `ProjectedMaps.lean` and pinned Mathlib:

- Write `L := T.range.mkQ.comp q.range.subtype`.
- `ker_mkQ_comp_rangeSubtype T p q hcomm (hq : IsIdempotentElem q) : L.ker = (rangeRestriction T p q hcomm).range`.
- `range_mkQ_comp_rangeSubtype T p q hcomm : L.range = (quotientProjection T p q hcomm).range`.
- `projectedCokernelEquiv T p q hcomm hq : (q.range ⧸ (rangeRestriction T p q hcomm).range) ≃ₗ[K] (quotientProjection T p q hcomm).range`.
- `projectedCokernelEquiv_apply_mk` exposes the canonical representative law: the underlying value at the class of y is `T.range.mkQ (y : F)`.

The kernel equality uses exactly y=q y=T x implies y=T(p x). The range equality and equivalence reuse `Submodule.range_mapQ`, `LinearMap.range_comp`, `LinearMap.quotKerEquivRange` and quotient transport by equal submodules. No hypothesis of finite dimension, Fredholmness, a continuous projector, or an already identified cokernel is added. Only hq is needed for the cokernel equivalence. Independent_audit reviews these files and extends public consumer/axiom checks after the definitions are available.

CP12 feeds the existing actual kernel and cokernel actions of original-window-6 `FredholmInvolution.lean` and `FredholmSignSectors.lean`; it does not redefine their trace, sign index, index-composition or tensor-index nodes. Its 13 declarations have now passed strict independent verification, including both actual equivalences and representative laws. Original-owner `FredholmTraceSector` is a consuming draft awaiting integration, not a verified module in this packet.

## CP13 actual exterior-power character: frozen before implementation

Claim [7441357131](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441357131), local freeze: 2026-12-05 16:31:26 UTC. The latest main and all 37 second-page registrations were checked before claiming this complementary finite-dimensional factor from manuscript lines 1776–1783. The Hardy shifts, Koszul operator, its harmonic calculation, and original-owner index/trace/tensor modules are outside this node.

`ExteriorScalar.lean` (reuse_bridge) works over `{R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]`:

`exteriorPower_map_smul_id (q : ℕ) (a : R) : exteriorPower.map q (a • (LinearMap.id : V →ₗ[R] V)) = a^q • (LinearMap.id : (⋀[R]^q V) →ₗ[R] (⋀[R]^q V))`.

The negative-identity specialization is the same actual exterior-power map. Reuse `exteriorPower.linearMap_ext`, `exteriorPower.map_apply_ιMulti`, and the alternating-map simultaneous-scaling identity. No finite-dimensional hypothesis is needed for this layer.

`ExteriorTrace.lean` (proof) works over `{K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]`:

- `trace_exteriorPower_neg_id (q : ℕ) : LinearMap.trace K (⋀[K]^q V) (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V))) = (-1 : K)^q * ((Module.finrank K V).choose q : K)`.
- `alternating_trace_exteriorPower_neg_id : (∑ q ∈ Finset.range (Module.finrank K V + 1), (-1 : K)^q * LinearMap.trace K (⋀[K]^q V) (exteriorPower.map q (-(LinearMap.id : V →ₗ[K] V)))) = (2 : K)^(Module.finrank K V)`.

Reuse the pinned `exteriorPower.finrank_eq`, trace linearity and `Nat.sum_range_choose`. The formulas include dimension zero and arbitrary field characteristic. `ExteriorChecks.lean` (independent_audit) will check the actual map and both trace formulas, including zero dimension and characteristic two, and print every new declaration's transitive axioms. No scalar character formula is admitted as input.

Common primary context: `{𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]`, `T : E →L[𝕜] F`, `S : F →L[𝕜] E`.

The left error is `ContinuousLinearMap.id 𝕜 E - S.comp T`; the right error is `ContinuousLinearMap.id 𝕜 F - T.comp S`. Both hypotheses are Mathlib's `IsCompactOperator` on these actual maps. Kernel and quotient lemmas may be generalized to normed spaces if the primary specialization remains literal.

| Node | Declaration and conclusion | Inputs |
|---|---|---|
| NB03.CP1 | `finiteDimensional_ker_of_compact_leftError T S hL : FiniteDimensional 𝕜 T.ker` | Compact left error; restrict it to the actual closed kernel |
| NB03.CP2a | `exists_antilipschitz_kerOrthogonal_of_compact_leftError T S hL : ∃ K, AntilipschitzWith K (T.domRestrict T.kerᗮ)` | Compact left error; contradiction by unit vectors in the actual orthogonal complement |
| NB03.CP2b | `isClosed_range_of_compact_leftError T S hL : IsClosed (T.range : Set F)` | CP2a; complete orthogonal complement and equality of restricted/original ranges |
| NB03.CP3 | `finiteDimensional_coker_of_compact_rightError T S hR hclosed : FiniteDimensional 𝕜 (F ⧸ T.range)` | Compact right error; actual quotient map and the closed range |
| NB03.CP4 | `isFredholm_of_compact_parametrix T S hL hR : T.IsFredholm` | CP1, CP2b, CP3; prove all five fields, including strictness and complemented kernel |

CP1 and CP3 are assigned to reuse_bridge (`Kernel.lean`); CP2 and CP4 to proof (`ClosedRange.lean`, `Fredholm.lean`); independent_audit owns `AUDIT.md` and `Checks.lean`. Root owns graph, assembly documentation, receipt and publication files. No agent edits another agent's source.

The consumer is original SignedPencils P02.03.a. Actual Toeplitz construction, compactness of its commutators, Koszul construction, equivariant indices, tautological K-class, singular-value gap bundles and cover multiplication remain separate obligations owned by the original team. This packet does not assume any of them as a substitute for a proof.


## Continuation nodes fixed before implementation

After the compact-kernel and closed-range proof bodies were available, the next local proof signatures were fixed on 2026-12-05. They continue the same compact-parametrix auxiliary rather than claiming the project's separate Toeplitz or K-theory constructions.

- NB03.CP5, `Reverse.lean` (reuse_bridge): from `hT : T.IsFredholm`, produce one bounded `S : F →L[𝕜] E` with both actual compact errors; state the exact iff with CP4. The proof uses Mathlib's genuine finite-rank quasi-inverse, then proves that those finite-rank continuous errors are compact. No Fredholm hypothesis is used in the forward CP4 direction.
- NB03.CP6, `Perturbation.lean` (proof): for `hT : T.IsFredholm` and `hK : IsCompactOperator K`, prove `(T + K).IsFredholm`, using the same actual parametrix and compact ideal operations.
- NB03.CP7, same file (proof): with those hypotheses, prove `(T + K).index = T.index` via the real affine path and Mathlib's locally constant Fredholm index.

Root and independent_audit will independently inspect the existential witness, signs, compositions and integer index convention before publication.

- NB03.CP8, `Invariant.lean` (root): for actual closed submodules A≤E and B≤F preserved respectively by T and S, prove that the restriction T:A→B is Fredholm using the restricted same S and the compact errors. A preliminary theorem proves compactness of an actual continuous linear restriction into a closed target. This gives the generic incoming lemma for the ± eigenspace applications; the manuscript's involutions and Toeplitz operators remain to be constructed by their owners.

## Equivariant continuation fixed before implementation

- NB03.CP9, `Eigenspace.lean` (proof): prove `mapsTo_eigenspace_of_intertwines` and `isFredholm_restrict_eigenspace_of_compact_parametrix` for any scalar σ, actual bounded endomorphisms U,V and actual intertwiners T,S. The eigenspaces are closed kernels of U−σ id and V−σ id; σ=±1 is a specialization. This proves only Fredholmness on the actual chosen eigenspaces.
- NB03.CP10, `Adjoint.lean` (independent_audit): from just the compact right error id_F−TS, prove finite dimensionality of the actual ker(T.adjoint), by compressing the right error onto the orthogonal complement of the actual range. No closed-range or compact-adjoint theorem is assumed. Root will independently inspect this proof.
- NB03.CP11, `EquivariantParametrix.lean` (root): if U²=id_E, V²=id_F and VT=TU, then S'=(S+USV)/2 intertwines V,U and has both compact errors whenever S does. S need not already intertwine. The same literal S' will be passed to CP9 for the two signs.
