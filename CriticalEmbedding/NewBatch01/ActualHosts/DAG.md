# Actual angular-pencil host consumers

These seven sources form a twelve-declaration packet following the
70-declaration continuation published as 2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a.
Their exact source hashes and declarations are frozen in Exports.json. The
later HostRefinements sources are not included in this packet's imports or
verification count.

| Node | Frozen target and dependency | Owner and path |
|---|---|---|
| AH1 | Given the same homogeneous continuous linear pencil L, an actual projective coordinate equivalence e:(R times P) to X, the true square condition, specified center corank r>=4 and its actual onto angular normal map, produce ordinary-rank charts and compact jet guards in the subtype where ker(L(e(1,p))) has dimension two. Obtain tangent surjectivity from PC2's radial annihilation. Consume PC4b, transport the equal kernel predicates by the identity on P, preserve Q(e(1,host)) for every original Q, and derive model dimension plus five = dim X from the same e. Normalize explicitly by homogeneousCoefficientNorm(Q.comp e), not by an unspecified norm. | proof / Projective.lean |
| AH2 | Consume AH1 for the actual mixedStressRieszPencil and then identify its kernel with the same original mixedStressPencil. Derive the square condition from the actual onto shape map and dimension budget, as in PC3. Output charts of the original mixed pencil's ordinary rank locus, original angular covector readings, compact guards, all-normalized-Q finite jet floors, and model dimension plus five = dim V. | proof / MixedStress.lean |
| AH3 | Prove that the actual RectPivotData(r-2,2,2) times free-coordinate host model is nontrivial when r>=4. For original quadratics on an analytic host, reuse B07's published ParametricWitness.exists_finite_unit_angular_menu_of_smooth_family on the genuine compact coefficient sphere. Produce finite unit directions and actual affine-line iterated derivatives. The jointly smooth parameter here is the linear quadratic coefficient, not a material parameter. | reuse / UnitJetMenu.lean |
| AH4 | For the concrete composition G.trans R.symm, where G is ordinaryPivotChart row col F and R is submersionPredicateChart for the same analytic submersion chart H, construct the ambient left inverse Psi(y)=ordinaryPivotRead row col F (H y). At every source point u prove that the host value lies in H.source, Psi is analytic there, and Psi composed with the ambient host reading agrees locally with the identity. Apply the actual derivative chain rule to obtain fderiv Psi composed with fderiv host = id and hence injectivity of fderiv host. H and its inverse analyticity are the existing SC1 outputs; no derivative injectivity or left inverse is assumed. | reuse / OrdinaryImmersion.lean |
| AH5 | For a fixed analytic coordinate host sigma on a compact K in a finite dimensional nontrivial real model Z, and every nonzero original quadratic having nonzero germ at all points of K, apply B07's published UniformAnalyticSublevel open-host theorem to the genuine compact quadratic coefficient sphere. Produce positive C, epsilon and positive integer A, uniform over every quadratic of coefficient norm one, bounding the same Haar measure of {x in K : abs(Q(sigma x)) <= t} by C times t^(1/A). First give the coordinate-quadratic statement, then transport through homogeneousCoordinateEquiv to Q(1,sigma x), using exactly homogeneousCoefficientNorm. | root / QuadraticSublevel.lean |
| AH6 | With exactly the transverse square-pencil inputs of PC4b, consume its actual ordinary-host producer and the same-chart compact guard. Produce d, U, the derived dimension plus four, ordinary accumulation, and through each actual ordinary point a chart e and positive closed-ball radius delta chosen before the measure or quadratic. For every additive Haar measure on that actual model, apply AH5 and AH3's model nontriviality to obtain C>0, epsilon>0 and A>0 uniform over all original Q of homogeneousCoefficientNorm one on that same closed ball. The original ker(B+D x) dimension-two subtype remains the target. | proof / PencilSublevel.lean |
| AH7 | Extend the coefficient-sphere adapter to a supplied actual host family sigma:P times Z to E, jointly smooth on one open O, with a fixed compact P0 times K contained in O. For every material p in P0 assume angular analyticity and the original nonzero-Q germs on K. Apply the same published B07 producer with parameter (coefficient,p), producing C, epsilon and A before both p and normalized Q. First prove the coordinate-quadratic version, then the original affine reading with the same fixed homogeneousCoefficientNorm. Material analyticity is not a hypothesis. | root / QuadraticFamilySublevel.lean |

The dependencies are PC2 -> AH1, PC4b -> AH1, PC3 -> AH2 and AH1 -> AH2.
J1/J2 and the published B07 ParametricWitness producer feed AH3. AH3 must not
reprove the generic analytic witness, unit-vector normalization, ray-derivative
identity or compact witness-cover results already available from B07.
RC and SC1 feed AH4. This is the concrete chart composition, not a claim about
an arbitrary black-box chart returned by SC2. It complements the original
P04/SchurFamilyLift smooth inverse at free coordinate zero and B02's tangent
bundle immersion: neither supplies this rank-host ambient derivative result.
The bounded reuse check covered the full main tree at
85d84da3cae1060f00e0c2e48a00d1539e2d54ba and Issue 1 through 7442683587.
AH5 uses the B07 producer published in 78b81fa5167c954496b28462b5d38e06a164c099,
UniformAnalyticSublevel blob f3e466516152ed2493f5220cc031b28b7c71cb2b.
It does not reprove unit-ray witnesses, derivative boxes, Fubini or the uniform
sublevel bound. Only the actual quadratic family and its coordinate norm are
adapted. The measure is additive Haar measure on the coordinate model; physical
rank-stratum area, sampling density and varying-material uniformity are not
conclusions. The determinant Hessian remains original P05.02.a, and actual
mixed-event estimates remain original P05.02.c / Q02.04.
PC4b, CompactHostJetGuard, AH3 and AH5 feed AH6. No chart, compact guard,
ordinary accumulation, finite jet floor or sublevel estimate is a new premise.
AH7's bounded source/claim reuse review covered main b4664b32c378f24a97842aee77c39a096b313f22
and Issue 1 through 7442860556. Its smooth family, common compact guard and
nonzero angular germs are explicit upstream inputs. It does not produce that
family from a material-dependent high node, compare varying fiber norms, or
identify physical sampling measure. Empty compact parameter/guard sets remain
allowed. The producer must supply the actual nonempty positive-radius guards.
AH1--6 concern an original fixed material mark. AH7 is a conditional uniform
consumer of a supplied smooth material host family and common compact guard;
it does not produce such a family. The geometric existence of the shape map,
the signed high node and its transversality remain inputs.
Signs, selected frames, simple compatible roots, positive Gaussian Hessians,
physical speed floors and the ratio interval belong to the original team.
The rank-stratum hosts here do not constitute that complete opened-host package.

The host producers add no axiom or assumption that a chart, compact guard,
ordinary point, or finite derivative floor already exists. Ordinary points
accumulate at the given center by the consumed PC4b conclusion. The charts and
guards are chosen before the original quadratic. The finite menus selected by
AH1/2 have unrestricted directions. AH3 separately produces a unit-ray menu
by direct use of B07 and proves nontriviality of the actual model. No claim is
made that the particular AH1/2 menu is already normalized.
