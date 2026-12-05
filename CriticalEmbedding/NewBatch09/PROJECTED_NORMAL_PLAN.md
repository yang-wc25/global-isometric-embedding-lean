# Projected normal strain and the same initial radius

This plan precedes implementation. Intake: main
`503412ca3a8185d22246ae2d2cffee9ab0a7abe5`, after exact Git-blob
synchronization of 146 changes from `3c062c7`; no existing Lean source
changed. All 245 Issue #1 comments through 7442999049 were checked.
The only owned output path remains `CriticalEmbedding/NewBatch09/`.
No original shape producer, Q04, packet, endpoint, or spectral claim is taken.

## Reuse

Use the actual definitions and proved producers in
`Installation.InitialShapeRadius`: `nativeSecondFormArray`,
`contDiffOn_chartSecondFormArray`, `nativeSecondFormArray_eq_scaled`,
and `exists_finite_native_initial_shape_radius`.
Use Mathlib's self-adjoint orthogonal projection identity and
`starProjection_eq_self_iff`, not a new projection construction.
Use NS1's public bilinear pairing and NS2's genuine-normal EqOn.
The actual first derivative range and both tensor slots remain unchanged.

## Fixed dependency graph and files

| Node | Sole file | Owner | Contract |
|---|---|---|---|
| B09.PN1 | `Normal/ProjectedHessianPair.lean` | reuse/bridge | A genuine normal vector pairs with the actual projected Hessian exactly as with the raw Hessian. Separately derive C-infinity regularity of the actual native second-form array on a true affine chart preimage by reusing the existing smooth immersion and scaling producers. |
| B09.PN2 | `Normal/ProjectedNormalStrain.lean` | proof | NS2 plus PN1 gives the complete mixed tensor EqOn with minus twice the normal/projected-Hessian pairing. Under C2 F, C^(max 1 k) N, actual C^k projected array, and normality throughout an open O, prove the full order-k Leibniz bound and its nonnegative weighted version. |
| B09.PN3 | `Normal/InitialShapeStrain.lean` | root | Consume the existing finite initial shape radius for one fixed smooth immersion and finite compact material menu. Choose one positive radius before all later normal fields and orders k <= J, and derive the divided full normal-strain jet bound from PN2 and the same actual shape bounds. |
| B09.PN4 | `Normal/ProjectedChecks.lean` | independent audit | Exact signatures and all public axiom queries, sign/two-slot/regularity/quantifier checks, and a true projected tangential-Hessian cancellation regression where feasible. |

Edges: Mathlib/InitialShapeRadius/NS1 -> PN1;
NS2+PN1 -> PN2; PN1+PN2+existing finite-radius producer -> PN3;
PN1+PN2+PN3 -> PN4.
All candidates stay explicitly unverified until real Lake, fresh strict Lean,
and exact-name axiom receipts exist. The same three direct agents and root
single finite build queue continue; no descendant, branch, schedule or timer.

## Mathematical contracts

For `Q F := Installation.nativeSecondFormArray F` and x in open O:

```text
normalMixedTensor F N = -2 * normalHessianPair N (Q F)   on O
||D^k normalMixedTensor F N(x)|| <=
  2 * sum(d=0..k) choose(k,d) ||D^d N(x)|| ||D^(k-d) Q F(x)||
```

The pointwise projection pairing only needs a normal vector at that point.
Cancellation of the derivative of N uses normality on the whole open set
and differentiability there. The jet statement separately requires actual
C^k Q F. The price of N ends at k, while k=0 still requires C1 N.

For the fixed immersion P, maximal charts e_i, compact K_i within their true
targets, positive mu and epsilon, and a finite grade J, use the original
producer to choose s0 > 0. For all later i, 0 < s <= s0, centers c, observations
y with c+s*y in K_i, open O containing y and mapped into e_i.target, genuine
normal fields N on O, and k <= J:

```text
||D^k normalMixedTensor(nativePosition(P o e_i.symm,c,s),N)(y)|| / mu
  <= 2 * epsilon * sum(d=0..k) choose(k,d) ||D^d N(y)||.
```

The compact K_i need not be open. The open normality germ O is separately
retained. No requirement c in e_i.target is introduced: nativePosition's
subtracted value at c is a constant translation. Finite index types may be
empty. Radius selection precedes N and k, but follows the one actual
immersion, material menu, mu, epsilon and J.

## Independent objections and boundaries

A smooth map alone does not make Q F smooth across a rank change:
F(t)=t^2 on the real line has Q F(t)=0 for t != 0 and Q F(0)=2.
Thus the extra shape regularity in PN2 is necessary for the proposed
Leibniz proof. PN1's immersion corollary supplies it for the actual initial
map using an already-proved source. This example rejects an invalid
weakening of an auxiliary interface; it is not a counterexample to Theorem 1.

Projection can remove a tangential Hessian without bounding that Hessian.
The resulting estimate prices the actual projected shape, but it is not
the entire strengthened-frame tensor A E^T II / mu from the manuscript.
Any frame/strength and standardized class estimates remain upstream.

PN3 concerns one fixed smooth immersion and its genuine initial radius.
It does not assert one radius uniform over an unknown future history or
all comparison maps. The historical cross term and self-Gram remain.
No corrected increment, normal field, initial immersion, parallelization,
or uniform Q04 contraction is manufactured as a premise-free conclusion.
