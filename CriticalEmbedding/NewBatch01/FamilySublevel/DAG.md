# AH17: uniform model-measure decay for the actual persistent Gram family

The graph precedes implementation. It follows a complete 328-comment review
through 7444122538 and exact synchronization of main
c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3: 188 changed published blobs only in
NewBatch04, NewBatch05 and NewBatch06. Only this window's FamilySublevel/Gram.lean
is assigned to the original reuse_bridge agent. No generic B07 source or
actual material Schur producer is reassigned.

## Exact node

`exists_persistent_gram_unit_mixedStress_sublevel_bound` keeps every input
of AH16b: j, C, e, G, sigma, p0, compact angular K, open O, its reference
slice containment, joint smooth sigma and actual G coefficient map on O,
positivity only on O, and reference-only angular analyticity and nonzero
germs of every nonzero original quadratic. Add finite-dimensional Z and
its Borel measurable structure. D stays an arbitrary real normed space.

For the same actual xi(p,x)=e(1,sigma(p,x)) and
nu(p,x)=inverse(sqrt(G(p)(xi(p,x)))) smul xi(p,x), the conclusion is:

    exists U : Set D,
      IsOpen U and p0 in U and U times K subset O and
      forall T : Set D, IsCompact T -> T subset U ->
      forall mu : Measure Z, IsAddHaarMeasure mu ->
      exists B epsilon : real, exists A : natural,
        0 < B and 0 < epsilon and 0 < A and
        forall p in T, forall Q : QuadraticForm real (StrongDual real V),
          homogeneousCoefficientNorm(Q.comp e.toLinearMap)=1 ->
          forall 0 < t < epsilon,
          mu {x in K | abs(Q(nu(p,x))) <= t}
            <= ofReal(B * t ^ inverse(real A)).

The open U is chosen before T and mu. B, epsilon and A are uniform across
every p in the chosen compact material guard T and every normalized
original Q. Empty T and K are permitted. There is no differentiation in
the measure parameter and no compact-ball assumption on D. A finite-dimensional
material application may choose a smaller compact closed ball in U using
Mathlib's neighborhood basis.

## Direct reuse and proof boundary

1. Take AH16b only once to obtain its actual U and finite unit-ray menu.
   AH16a supplies the same nu's joint smoothness on O.
2. Use L=e.symm.trans(homogeneousCoordinateEquiv E) and the genuine quadratic
   coefficient sphere. The test parameter is (p,b) in T times that sphere;
   the actual scalar family is b applied to outer(L(nu(p,x))).
3. Its joint smoothness gives continuity of each actual angular jet by
   B07 `continuousOn_angular_iteratedDeriv_of_contDiffOn`. Localize it once
   through `exists_localized_measurable_family`, preserving all germs on
   the open host and giving globally measurable angular slices.
4. For each parameter/mark, take the already proved AH16b jet witness.
   For order zero use its positive value neighborhood; for positive order
   use B07 `exists_parametric_local_sublevel_estimate_on` with the actual
   nonzero direction and continuous derivative floor. Feed these genuine
   neighborhoods and estimates directly to B07
   `exists_uniform_sublevel_of_local_witnesses`.
5. Translate the original Q through L and return to the same source K by
   the localized family's actual equality there.

The available `exists_uniform_sublevel_of_continuous_angular_jets_on_open_host`
still requires angular analyticity at every tested parameter. It is not a
valid shortcut here: later slices may be only smooth. No such extra
assumption, global measurability of sigma, or desired sublevel bound may
be added to this node. The generic boxes, directional estimates and finite
cover proofs are reused unchanged; this file is only their concrete
Gram/quadratic-family consumer.

This is a model Haar estimate. It does not claim physical sampling density,
independence of labels, intrinsic area constants uniform across materials,
or an absolute dimension-independent order. Those retain their upstream
owners. No source or result from this new scope is counted in UnitImmersion,
UnitMeasure or the two-name GramFamily packet.
