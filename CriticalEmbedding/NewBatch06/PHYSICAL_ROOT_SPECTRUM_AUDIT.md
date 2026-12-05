# Independent review of the continued physical root and spectrum

## The branch and its Hessian

The given real-linear physical maps X,F vary with a parameter x. The hypotheses require smoothness near x₀ of their values at each of the two fixed right vectors. Their complex physical columns are smooth because each entry is the first real evaluation plus i times the second. A smooth complex root g determines the moving columns U,V by adding g times the entrywise conjugates of the base physical columns. Complex conjugation is smooth as a real-linear map.

Along this branch, the physical chart equation states that the (0,1) entry of the complex symplectic matrix vanishes. For two columns, skew symmetry supplies the opposite off-diagonal entry and both diagonal entries vanish. Because g(x₀)=0, the moving U,V coincide at x₀ with the original columns, whose phase Gram is positive definite by hypothesis. The smooth positive Hessian theorem applied to U,V produces one H with H(x)U(x)=V(x) on a neighborhood of x₀.

The joint root-and-Hessian theorem calls the physical root continuation once. It feeds that same g, including its root equation, to the interpolation result. The solution graph z=g(x) is unique near (x₀,0) and g(x) has norm less than 1 near x₀. The conclusion is local on the parameter and complex chart. The right vector space needs only its real module structure, since all differentiations concern the parameter space.

## Persistence of the physical Gram

At x₀, the positive Gram of U,V gives a left inverse for the actual position columns U via the original marked-position theorem. This implies that those columns are complex-linearly independent. For a finite family of vectors in the finite-dimensional position space, independence is open. Continuity of U at x₀ therefore gives independence near x₀. Throughout that neighborhood, whenever the symmetric positive interpolant satisfies HU=V, the physical phase Gram equals Uᴴ Im(H) U and is positive definite. The theorem needs continuity only of the position table at the base point. Its assumptions on V and H are the pointwise interpolation, symmetry and positive weight conditions on a neighborhood.

## Spectrum on the continued root

The final consumer chooses g and H together in one call. It obtains continuity of the same moving U at x₀ from its smoothness there, recovers the base table from g(x₀)=0, and applies persistence to U,V,H. On the resulting neighborhood it forms Z from U using the positive square root of the imaginary weight of that same H. The equality ZᴴZ=T with T=phaseRowGram(U,V) identifies both the imaginary (0,1) entry and the real determinant of the actual physical pairing. Positive definiteness makes the determinant positive. The two explicit strictly signed roots belong to the spectrum of the operator built from Z; dividing the positive root by the absolute value of the negative one gives the positive ratio computed from T. This result preserves the joint root-graph uniqueness and supplies a pointwise spectral identity on the neighborhood.

## Production compilation

| Source | Public theorems | Strict receipt |
| --- | ---: | --- |
| PhysicalRootHessian | 2 | [Exit 0, 3.735 seconds](logs/attempts/20261205T184710.677083Z-PhysicalRootHessian.log) |
| PhysicalGramPersistence | 1 | [Exit 0, 2.329 seconds](logs/attempts/20261205T184749.102575Z-PhysicalGramPersistence.log) |
| PhysicalRootSpectrum | 1 | [Exit 0, 2.526 seconds](logs/attempts/20261205T185429.719026Z-PhysicalRootSpectrum.log) |

## Independent kernel audit

| Source | SHA-256 before and after verification |
| --- | --- |
| PhysicalRootHessian | `161c3c18078517824064ddf4e10093d17d701e4010f606ef1b829d4b13e060b5` |
| PhysicalGramPersistence | `d34501e5ad0e1817f23184dc7e6a68c978572d4cace8919d6552efa08cfb2ed8` |
| PhysicalRootSpectrum | `8c3b52e7ca9904ac4ed6ea511ab2cf43ba747548c9bc37ea1537f50c1e879ce4` |
| PhysicalRootSpectrumChecks | `43632f317e1ea8dc26afac914dcd4663037fa7cd025ef0cd267d30738956d39c` |

These four current file hashes agree with both sets of hashes in the verification record. The toolchain version command, explicit Lake target, default Lake build and fresh strict compile each exited 0, taking 0.066, 13.556, 2.138 and 2.121 seconds respectively. The strict run started at 19:10:20.034198 UTC on December 5, 2026. The verification record has SHA-256 `163d4526ffe25be4f884ceaddabe2675579ffd821e725eb4b874aab3cce87c27`. [Four-command verification record](logs/20261205T190736.522164Z-physical-root-spectrum-prepublication/result.json)

The four signatures and four transitive axiom reports match the complete public source declaration names exactly. Each theorem depends on `propext`, `Classical.choice` and `Quot.sound`. A scan of the four files found zero uses of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in Lean code. The raw strict log has SHA-256 `4b165665a8b1e6b8dded834c98300bf7f60429b5f6bab72493b7def4328d8959`. [Four signatures and their axiom reports](logs/20261205T190736.522164Z-physical-root-spectrum-prepublication/strict-axioms.log)
