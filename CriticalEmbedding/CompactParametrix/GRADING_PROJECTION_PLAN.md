# CP22: identify the genuine Hilbert and algebraic exterior-degree projections

This exact one-theorem interface is fixed before implementation.
Baseline main is c3d6c9fa51784459d99e52f9c9dc6fd025bea538. All 348 Issue 1
comments through 7444410132 were independently reviewed. The intervening
215-path B10/B01/B06/B07 comparison does not modify shared roots, dependency
pins, existing B03 sources or the currently queued CP21 sources. Fifty-one
nonhistorical source/document files matched their published Git blobs.

## Exact public statement

Only ExteriorGradingProjection.lean produces this one public theorem in
namespace CriticalEmbedding.CompactParametrix:

    theorem exteriorHilbertDegreeProjection_apply_equiv
        (m q : ℕ) (x : ExteriorAlgebra ℂ (Fin m → ℂ)) :
        exteriorHilbertDegreeProjection m q (exteriorHilbertEquiv m x) =
          exteriorHilbertEquiv m
            (GradedAlgebra.proj (fun r : ℕ => ⋀[ℂ]^r (Fin m → ℂ)) q x)

Both projections, the exterior algebra, its canonical grading and the blade
coordinate equivalence already exist. This adds zero definitions. There is
no positivity, nonzero-dimension, degree-bound, homogeneous-input, norm on the
raw exterior algebra, supplied projection equality or orthogonality premise.
Dimension zero and degrees greater than m remain inside the quantifiers.

## Reuse graph and mathematical obligation

The fixed Mathlib pin is 56a005855ea17e0b0958f73ec801ae140b0a1679, Lean 4.35.0.
Reuse ExteriorAlgebra.gradedAlgebra and GradedAlgebra.proj from Mathlib.
Reuse B03 CP17's actual starProjection, range identification, idempotence,
and the zero composition of different degrees. CP14e's exact inclusion
identifies the range with the same exterior-power submodule under the same U.

DirectSum.Decomposition.inductionOn reduces an arbitrary algebra element to
zero, a member of one genuine degree, and addition. On a degree-r element,
range plus idempotence gives its fixed component; composition with any
other-degree projection gives zero. On the algebra side,
GradedAlgebra.proj_apply and DirectSum.decompose_of_mem_same/ne give exactly
the same two cases. Equality of ranges alone would not establish this
operator identity. Both sides are linear, so the zero and addition cases close.

This route does not reproduce the exterior basis or any insertion/deletion
sign calculation. A basis proof using the published coherence laws is an
independent possible check, not a second producer.

## Existing consequences and independent consumers

Mathlib already supplies DirectSum.coe_decompose_mul_add_of_left_mem and
DirectSum.coe_decompose_mul_of_left_mem_of_not_le. Once the single new bridge
is available, these immediately express creation's degree shift and its zero
degree-zero output. Existing CP14's genuine creation/contraction adjoint and
CP17's self-adjoint projections give the contraction statements by adjoints.
Do not publish four new wrappers for these existing consequences.

ExteriorGradingProjectionChecks.lean will contain four anonymous independent
consumers and exactly one public axiom query:
1. The dimension-zero degree-zero projection fixes the actual vacuum U(1).
2. For q>m the genuine algebraic projection of an arbitrary x vanishes,
   using its comparison with the existing Hilbert mask.
3. For actual W_j = exteriorHilbertOperator (LinearMap.mulLeft ℂ (ι e_j)),
   verify P_(q+1).comp W_j = W_j.comp P_q and P_0.comp W_j = 0.
4. For the actual transported Clifford coordinate contraction C_j, obtain
   P_q.comp C_j = C_j.comp P_(q+1) and C_j.comp P_0 = 0 by taking adjoints.

The latter formulas are consumers, not additional public theorem counts.
They retain the actual creation/contraction definitions used by B04.
A private helper in the check file does not become a new production interface.

## Roles and boundaries

The existing reuse/definition agent owns only the producer and its reuse note.
The existing proof agent independently reviews the proposed proof and retains
the frozen CP21 producer. The existing audit agent owns only the CP22 checks
and audit. The root alone serializes all strict/Lake verification through the
same shared lock; no second compiler or agent team is started.

Original window 6 keeps its algebraic subtype-valued exteriorDegreeProjection,
bigrading, parity, trace and index. B04's K7 registration 7444410132 contains
the bounded Hardy weights and polynomial derivative, with its actual Q_d,
homotopy and harmonic kernel still downstream. None of those nodes is claimed.
This bridge joins the two already published B03/Mathlib projection objects.
No compilation or axiom result is asserted at this planning stage.

