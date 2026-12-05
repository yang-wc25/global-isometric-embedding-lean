# Independent review of right-vector election and physical Hessian realization

## The elected right mark

With b₁,b₂ fixed, the position and covector columns use the real-linear maps X,F at those same two real vectors. If the right vectors are dependent, both complex tables have the form wA,wB for one complex scalar w and two real matrices A,B. Their Hermitian pairing is |w|²(AᵀB−BᵀA)/(2i), which has zero real part entry by entry. Hence positive rank of the real part implies linear independence of the supplied pair. The stronger rank-nine hypothesis in the plane election suffices for this test.

The right election uses the pair b₁,b₂, rank at least nine of the original real Gram part, and existence of an independent evaluation of the three physical readings. The sign choice d=b₂ or d=−b₂ realizes the selected tables simultaneously, keeping b₁ fixed. Their same frame and closed real interval give a unique spectral ratio center and its inverse estimate. For each fixed real τ in that interval, both tables are restricted to the left pair (a,c₀+τc₁) using the same b₁,d. Their complex compatibility chart has derivative −4τ with respect to its right variable z at 0. Because τ≥l>0, this derivative is nonzero and the chart has only the root z=0 among finite complex z.

## The local root as the data vary

The contraction table depends on finitely many matrix entries evaluated on the two supplied right vectors. Eventual smoothness of the position and covector tables at each of these fixed vectors gives their simultaneous smoothness on a common neighborhood. Finite sums of their products give the required smooth table for each pair of left columns. Both the smoothness-of-table lemma and the resulting root theorem are public declarations.

At a base parameter x₀ with vanishing compatibility entry and nonzero imaginary Hermitian entry, the nearby root theorem supplies one smooth branch g with g(x₀)=0. For nearby x the original physical columns satisfy their chart equation at z=g(x). Uniqueness holds in a neighborhood of (x₀,0) in the joint space of the parameter and right-chart coordinate. This differs from the separate uniqueness statement at the fixed compatible mark for every finite z.

## The positive Hessian and actual spectrum

For a finite collection of physical columns, positive definite phase Gram and zero symplectic pairing give a symmetric H satisfying HX=F with positive definite imaginary weight. The proof calls the original marked-phase Hessian theorem on the columns of those very two matrices. The smooth version requires smooth matrix families locally, zero symplectic pairing locally, and positive Gram at the base point. It returns one matrix-valued H whose smoothness, symmetry, interpolation and positivity hold on a common neighborhood.

For the interval application, the data are X,F, the original left frame a,c₀,c₁, a closed interval [l,r] and a chosen t in its interior. The two restricted tables are XP(s) and FP(s), where P(s) has columns a and c₀+s c₁. Their entries are smooth in s by finite summation. The interval conditions give compatibility on a neighborhood of t and positive Gram at t. One application of the smooth Hessian theorem produces the H used both for interpolation and for forming the weighted columns. The same resulting operator has the explicit strictly positive and strictly negative eigenvalues near t. Its ratio agrees as a germ with the original plane ratio, giving equality of their derivatives at t. A derivative floor or a specified value at t comes from the selected plane interval. These arguments do not assume smoothness of a chosen matrix square root.

## Production compilation

| Production source | Public theorems | Strict receipt |
| --- | ---: | --- |
| PhysicalRightIndependence | 1 | [Exit 0, 2.333 seconds](logs/attempts/20261205T174826.360122Z-PhysicalRightIndependence.log) |
| PhysicalRightElection | 1 | [Exit 0, 2.527 seconds](logs/attempts/20261205T182023.962343Z-PhysicalRightElection.log) |
| PhysicalCompatibilityContinuation | 2 | [Exit 0, 2.325 seconds](logs/20261205T180646.744872Z-physical-compatibility-continuation/physical-continuation-strict.log) |
| PhysicalHessian | 2 | [Exit 0, 2.172 seconds](logs/20261205T180936.492912Z-physical-hessian/result.json) |
| PhysicalSpectralRealization | 1 | [Exit 0, 7.462 seconds](logs/attempts/20261205T182356.895920Z-PhysicalSpectralRealization.log) |

The audit source and verifier each name all seven declarations in these five production modules. The six files in the verification hash list consist of these five sources and `PhysicalRealizationChecks.lean`.

## Independent kernel audit

| Source | Verified SHA-256 |
| --- | --- |
| PhysicalRightIndependence | `d0c2578344fa5830a5a3404d54172d1b7b6ea5877781924a3ad722b90d30413f` |
| PhysicalRightElection | `8a32b569554fa45b46814c67fcc33e6a251a8800f93ff08028285b7cd28de14e` |
| PhysicalCompatibilityContinuation | `b014f5d67cd47d82f0ee02ec3b6fa3c258638f4d6081438a2e48123c06aa21b0` |
| PhysicalHessian | `50f821352a71917116330826a21f88f63646528e8b85273539b08fdbff95ac6d` |
| PhysicalSpectralRealization | `30aa63195c8571865c63ac0692baf6e73719241d9d493d620b8e7a7bc1195754` |
| PhysicalRealizationChecks | `6275b473bb50a74912084422416d760554534a8dfb96145be8f5525ad8d1e52f` |

All six current source hashes agree with the pre-build and post-build values. The toolchain version command, explicit Lake target, default Lake build and independent strict compile each exited 0. Elapsed times were 0.065, 12.484, 1.772 and 1.971 seconds. The strict run began at 18:38:54.196984 UTC on December 5, 2026. The verification record has SHA-256 `13a518cc38303f70e8c5527a558a4d910296163289db7697c3fae61904846588`. [Four-command verification record](logs/20261205T182923.532949Z-physical-realization-prepublication/result.json)

The raw strict output contains each of the seven public theorem signatures and their seven transitive axiom reports exactly once. Each theorem depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The declaration names and reported axioms agree independently with the verification record. A scan of the six files with comments excluded found zero uses of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in Lean code. The strict log has SHA-256 `bd3c1931ddea049cb11bda4c4a98b2b1392834a2ee61f4e3ed3c468a28700aad`. [Seven signatures and their axiom reports](logs/20261205T182923.532949Z-physical-realization-prepublication/strict-axioms.log)
