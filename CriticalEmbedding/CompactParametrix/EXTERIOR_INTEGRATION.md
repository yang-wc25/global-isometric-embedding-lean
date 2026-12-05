# Exact outgoing interfaces for the Toeplitz–Koszul argument

Source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
especially the actual operators and index calculation at lines 1736–1783.
This record describes dependencies and object identities, not a proof of the
whole argument. It does not reassign any original-window or B04 node.

| Manuscript operation | Actual Lean object and producer | Current boundary |
| --- | --- | --- |
| Exterior scalar action and alternating character | CP13's `exteriorPower.map` on Mathlib exterior powers | Published and fully read back in `541e91e33af26eacbdcdc49251db6d27b56ef945`; prepublication checks and a separate actual reconstruction of all three readback modules pass, with all four exact standard-axiom queries. |
| Complex exterior factor | CP14 `exteriorHilbertEquiv`, from the actual blade basis to `EuclideanSpace ℂ (Finset (Fin m))` | Published in 551883148319e1b8760d36deb85f3b2c50b9b72f; strict checks, explicit Lake, full readback and an actual six-module reconstruction all passed. |
| Coordinate wedge and contraction | `LinearMap.mulLeft` with the actual exterior generator and `CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj j)` | Their genuine coefficient matrices satisfy the conjugate-transpose theorem, and the corresponding actual Hilbert-adjoint identity has passed strict Lean, independent consumers and explicit Lake. |
| The degree-q subspace | CP14e actual exterior-power submodule, its blade coordinates, and `LinearIsometry.piLpExtendByZero` | The producer and four independent consumers passed strict Lean and the complete 2920-job combined Lake gate with ten standard-axiom closures. Source221eb759 has complete44-file readback and an actual six-module postpublication rebuild with20 exact standard-axiom queries. |
| Orthogonal projection onto one actual exterior degree | CP17 uses Mathlib `Submodule.starProjection` on CP14e’s actual range | The repaired producer and five independent consumers passed strict Lean and the complete 2920-job combined Lake gate with all seven standard-axiom closures. B04 retains Hardy/total-degree projections and completion. |
| A Hilbert tensor with that finite factor | CP15 `tensorEuclideanEquivPiLp` | Published in 551883148319e1b8760d36deb85f3b2c50b9b72f and independently rebuilt from full readback. All four declarations have standard axiom closures. Actual tensor completeness is derived from H through the finite-coordinate isometry. |
| Compact Hardy commutator with an exterior coefficient | CP16 `TensorProduct.mapL` | The producer and four real consumers passed strict Lean and the complete 2920-job combined Lake gate with all three exact standard-axiom closures. It directly consumes B04's published `MatrixBlocks` and actual Hardy `Commutator`. |
| Same original finite parity representation in full Hilbert coordinates | CP18 consumes original `P02.parityExteriorSpace` and `parityExteriorAction`, CP14e, and existing Pi/index equivalences | Eight signatures were frozen before implementation. Both producers passed strict Lean after only the three bridge file formats were aligned with the original legacy-module boundary. The repaired independent consumers passed strict Lean with all eight standard-axiom queries; the joint explicit Lake gate completed2684 jobs; actual sum/action diagrams retain the same objects and leave sign/trace with the original owner. |
| Actual projection onto the same finite parity range | CP19 identifies the original filtered sum of CP17 projections with CP18's actual range.starProjection | The exact operator identity passed strict Lean; its repaired independent consumer passed strict Lean and its exact standard-axiom query; the joint explicit Lake gate completed2684 jobs. No new projection or generic range/fixed theorem is introduced. |
| Actual bounded Koszul differential and square modulo compacts | B04/original P02, consuming the preceding interfaces | Not produced or counted by this packet. The actual creation/contraction algebra, shift relations and finite sums must all refer to the same operators. |
| Harmonic kernel in the full Hilbert space | Algebraic exactness plus genuine finite total-degree projections and density, in the existing upstream scope | Still separate from polynomial exactness and from CP15's completeness proof. |

## Literal algebraic-to-Hilbert transport

B04's current `ExteriorFiber m` is the actual
`ExteriorAlgebra ℂ (Fin m → ℂ)`. Therefore the finite exterior-coordinate change
on the polynomial/Hardy tensor is the existing linear equivalence
`(exteriorHilbertEquiv m).lTensor (HardySpace m)`. On a pure tensor it is exactly
`y ⊗ ω ↦ y ⊗ exteriorHilbertEquiv m ω`. No second exterior basis or new
polynomial normalization is needed.

For a blade s, CP14's basis law and CP15's inverse-single law identify this
with the actual finite Hilbert coordinate supported at s. For an actual
degree-q element x, CP14e's commuting square identifies its full-algebra
inclusion with
`exteriorDegreeInclusion m q (exteriorDegreeEquiv m q x)`. These are the same
algebra elements and coordinates used in the operator transport. B04 retains
its thin adaptation and all polynomial/Hardy producers.

The bounded operator associated to a finite sum of actual shifts and
contractions must use `TensorProduct.mapL` and `exteriorHilbertOperator`.
Its equality with the transported algebraic differential is a pure-tensor
calculation using the existing `mapL_tmul` and
`exteriorHilbertOperator_apply_equiv`; it is not an assumption of the final
analytic statement. CP15 then provides the completeness needed to invoke
Mathlib's existing tensor-adjoint theorem.

## Degree and endpoint checks

The manuscript differential multiplies by one coordinate and contracts one
exterior generator. Its two degree changes are therefore +1 and -1, so the
same total degree k+q is preserved. The adjoint has the reversed changes.
The polynomial contracting homotopy is only used on fixed finite total-degree
spaces; this record does not assert that this homotopy is bounded on the whole
Hilbert space. The full-space harmonic conclusion additionally needs actual
orthogonal projections and density, as stated in the manuscript.

The analytic sphere relation is used for m>0. B04's already published
`hardyShift_sum_adjoint_comp` explicitly takes that hypothesis. CP13's valid
m=0 algebraic character and CP15's empty-index behavior do not assert a
normalized sphere measure or a shift-sphere identity in dimension zero.
No new mathematical obstruction or irreparable counterexample is claimed.

This dependency record adds no Lean source, no theorem count, no assumption to
Theorem 1, and no ownership claim beyond CP13–CP19.


CP20's two generic square-zero Hilbert theorems passed strict Lean and the
2684-job joint explicit Lake gate. B04 requested these exact interfaces in
7443624618, and 7443667955 registered them before implementation. They do
not identify the concrete Hardy kernel. The existing
`fredholm_restrict_of_compact_parametrix` can later consume B04's actual
`D`, its same compact square error, closed even/odd sectors and genuine
bidirectional interchange directly. No second restriction theorem is needed.


CP20 source commit `fe3b1384bb3308e73c09a433e51007c3d9841a4a` has complete
nineteen-file readback and two downloaded sources; the separate actual
postpublication reconstruction is recorded below. CP18/19's separate five-source allowlist identifies the
original algebraic parity representation with the finite Hilbert factor and
its actual orthogonal parity projection. It does not choose the completed
Hardy tensor's even/odd carriers or prove the concrete total-degree kernel;
those actual instances remain B04's next consumers.

## Published parity and harmonic interfaces after reconstruction

CP18/19 are published in `7c9e53c85b32a9cd14019ade16807e8ee0967d7a`;
CP20 is published separately in `fe3b1384bb3308e73c09a433e51007c3d9841a4a`.
Their seven downloaded sources were genuinely rebuilt in the shared
postpublication gate: 2684 jobs, exit zero, fourteen stable source hashes,
and eleven exact standard-axiom closures. The separate verification records
and joint independent audit give the chronology and warnings.

`HARMONIC_QD_REUSE_AUDIT.md` supplies the remaining same-degree preimage
and commutation proof outline for B04's actual total-degree projections.
`TOEPLITZ_CONSUMER_HANDOFF.md` identifies the already available compact-limit
and dense-induction results and the still-required concrete multiplier
identities. These documents add no Lean claims or ownership. The original
Fredholm/index owner and B04 retain their concrete production boundaries.
