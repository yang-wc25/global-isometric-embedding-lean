# AH16: the actual varying-Gram family

This graph is fixed before either production source is written. The last
claim review read all 318 comments through 7444020744; published main
078f11997b6a2493f372d446d44d1f9b1c704a0b was synchronized by the exact Git
blob identities of 67 changed files. The changes are confined to
CompactParametrix and NewBatch09 and do not replace this window's sources.

## Shared objects and hypotheses

D is a real normed material space, Z a real normed angular model, E a
finite-dimensional real affine model. Keep the actual mixed-stress inputs
j:S equiv SymmetricSquare V, C:S toL W, and
e:(real times E) equivL StrongDual real V. The family is sigma:D times Z
to E and G:D to QuadraticForm real (StrongDual real V). Set

- xi(w) = e(1, sigma(w));
- nu(w) = inverse(sqrt(G(w.1)(xi(w)))) smul xi(w);
- chi = homogeneousCoordinateEquiv E;
- L = e.symm.trans chi;
- b(w) = quadraticCoefficientFunctional((G(w.1)).comp L.symm.toLinearMap).

The regularity input is the actual coefficient map b, not a new norm on
the bare algebraic type of quadratic forms. On the supplied O, sigma and
b are ContDiffOn real infinity and every G(w.1) is positive definite.
Positivity is only required for w in O. No regularity of a matrix square
root, moving physical frame, normalized reading, or target derivative
floor is assumed.

| Node and owner | Exact output and reuse |
|---|---|
| AH16a / root / Smooth.lean | `mixedStress_gram_family_contDiffOn`: under the preceding hypotheses, the actual nu is jointly ContDiffOn real infinity on O. For every w in O return strict positivity of the original Gram reading, G(w.1)(nu(w))=1, equality of the original mixedStressPencil kernels at nu(w) and xi(w), and every original Q reading Q(nu(w))=(G(w.1)(xi(w)))^-1*Q(xi(w)). Obtain the scalar Gram evaluation from b applied to the actual quadratic feature, use Mathlib sqrt/inverse/smul calculus, and directly reuse AH11a for the pointwise conclusions. O need not be open. |
| AH16b / proof / Persistence.lean | `exists_persistent_gram_unit_mixedStress_ray_menu`: add Nontrivial Z, open O, compact K, {p0} times K contained in O, angular analyticity of sigma only at the reference p0, and nonzero germs there for every nonzero original Q evaluated at e(1,sigma). Produce an open V containing p0, V times K contained in O, one finite unit-direction/order menu s, one finite N and positive c. For every p in V, every original Q with homogeneousCoefficientNorm(Q.comp e)=1, and every x in K, some j in s has j.order<=N and the actual derivative of Q(nu(p,x+t*j.direction)) at t=0 greater in absolute value than c. Use AH16a and the existing AH10 coefficient-sphere/tube producer on L(nu); at the reference parameter G(p0) is a fixed quadratic, so the actual normalized slice is analytic and its nonzero germ follows from AH11a's nonzero scalar factor. No perturbed slice is required to be analytic. |

Dependencies: AH11a and the original quadratic-coordinate identities feed
AH16a. AH16a plus AH10a feed AH16b. The original mixed-stress, Schur and
material-family producers retain their owners. B07's generic finite angular
menu, multiplier and sublevel statements are not reimplemented.

The model's actual jointly smooth sigma and Gram coefficient family remain
inputs supplied by the upstream material construction. The same finite
menu is shared across the resulting neighborhood, but its selected witness
may depend on the material, quadratic and angular mark. No prescribed
box index, intrinsic area uniformity, physical sampling density or absolute
dimension-independent order is asserted.

This scope is separate from the published PencilGeometry seven names,
the UnitImmersion two names and UnitMeasure two names. It starts with no
compilation or axiom result claimed. Only the existing three direct agents
are used; no descendants, new branch or scheduled job is created.
