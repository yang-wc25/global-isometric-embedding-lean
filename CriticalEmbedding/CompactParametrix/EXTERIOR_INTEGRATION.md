# Exact outgoing interfaces for the Toeplitz–Koszul argument

Source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
especially the actual operators and index calculation at lines 1736–1783.
This record describes dependencies and object identities, not a proof of the
whole argument. It does not reassign any original-window or B04 node.

| Manuscript operation | Actual Lean object and producer | Current boundary |
| --- | --- | --- |
| Exterior scalar action and alternating character | CP13's `exteriorPower.map` on Mathlib exterior powers | Published and fully read back in `541e91e33af26eacbdcdc49251db6d27b56ef945`; prepublication checks and a separate actual reconstruction of all three readback modules pass, with all four exact standard-axiom queries. |
| Complex exterior factor | CP14 `exteriorHilbertEquiv`, from the actual blade basis to `EuclideanSpace ℂ (Finset (Fin m))` | The basic model, matrix and adjoint producers plus independent consumers passed strict Lean and explicit Lake; source publication is the next recorded gate. |
| Coordinate wedge and contraction | `LinearMap.mulLeft` with the actual exterior generator and `CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj j)` | Their genuine coefficient matrices satisfy the conjugate-transpose theorem, and the corresponding actual Hilbert-adjoint identity has passed strict Lean, independent consumers and explicit Lake. |
| The degree-q subspace | CP14e actual exterior-power submodule, its blade coordinates, and `LinearIsometry.piLpExtendByZero` | Revised draft after recorded typeclass and type-mismatch diagnostics; the next degree-sector check remains pending. |
| Orthogonal projection onto one actual exterior degree | CP17 uses Mathlib `Submodule.starProjection` on CP14e’s actual range | Registered and frozen; the source has not been compiled. B04 retains Hardy and total-degree projections/completion. No algebraic grading projection is duplicated. |
| A Hilbert tensor with that finite factor | CP15 `tensorEuclideanEquivPiLp` | All four producer declarations and five independent consumers passed strict Lean and explicit Lake. Completeness of the actual tensor is derived from completeness of H by the genuine finite-coordinate isometry. |
| Compact Hardy commutator with an exterior coefficient | CP16 `TensorProduct.mapL` | The first actual strict run found a deprecated name and a function/CLM composition mismatch, now repaired and awaiting recheck. Finite-block compactness is consumed directly from B04's published `MatrixBlocks`; its actual `Commutator` is the independent consumer input. |
| Same original finite parity representation in full Hilbert coordinates | CP18 consumes original `P02.parityExteriorSpace` and `parityExteriorAction`, CP14e, and existing Pi/index equivalences | Eight signatures frozen and claim 7443077531 read back before implementation; source drafts are uncompiled. The actual sum and action diagrams do not repeat the original sign/trace results. |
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
Theorem 1, and no ownership claim beyond CP13–CP18.
