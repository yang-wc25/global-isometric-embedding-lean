# Independent audit of the complex sphere moments

The three producer sources define a normalized probability measure on the actual unit sphere in positive complex dimension and compute the sphere mean of every squared holomorphic monomial. I compared the public declarations with M2AxiomTargets.json, the queries in M2Axioms.lean, and their native outputs. All four lists contain the same 21 distinct names in the same order. Every closure contains precisely `propext`, `Classical.choice` and `Quot.sound`.

## Checksums and compilation receipts

Each command below returned zero. Its current source SHA-256 matches both input digests in its receipt. The SHA-256 of the raw compiler output matches the recorded digest.

| Module | Receipt | Source SHA-256 | Raw log SHA-256 |
|---|---|---|---|
| ComplexAmbientHaar | m2a-haar-01 | b5e76aca2249f795a4b66f8fac32202e67c963b3167645bf10036fe6cd10ef36 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| RadialGaussianMoments | m2b-radial-02 | 14ee87dcb10a6fe158307fb7838da6d3c864d99965e876c9e8a085552577520b | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| SphereMonomialMoments | m2c-sphere-02 | 7fde90577552281316f24b0a28c9a529efde26d5a72480a3db7feec8480d09e4 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |
| M2Axioms | m2-axioms-02 | 189664aca1f9e8a3b354c1c2836f02ca53856959b79ab365c49f81f6962f5a7d | d77c6c422dcd4d22dcd5c8a47a8a6bc2323e035067385f891b8060d5f55b8cd0 |

## Exact names inspected

All names have the namespace `CriticalEmbedding.NewBatch04`.

- **M2a · ComplexAmbientHaar (7)**. `complexAmbientEquiv`, `complexAmbientEquiv_apply_coord`, `complexAmbientEquiv_norm_sq`, `complexAmbientHaar`, `complexAmbientHaar_isAddHaarMeasure`, `integral_complexAmbientHaar`, `complexAmbientGaussianMonomialMoment`.
- **M2b · RadialGaussianMoments (3)**. `radialGaussianMoment`, `radialGaussianMoment_pos`, `radialGaussianMoment_zero`.
- **M2c · SphereMonomialMoments (11)**. `ComplexUnitSphere`, `complexSphereProbability`, `complexSphereProbability_isProbabilityMeasure`, `complexSphereSurfaceMass_pos`, `complexSpherePolarIntegral`, `complexMonomialSq`, `complexMonomialSq_smul`, `sphereGaussianMonomialFactorization`, `sphereSurfaceMonomialMoment_mul`, `complexSphereSurfaceMass_mul`, `sphereProbabilityMonomialMoment`.

## Mathematical scope

- **Ambient measure.** The inverse of the finite PiLp continuous linear equivalence pushes the product of complex Lebesgue measures onto the actual complex Euclidean space. The Gaussian exponent is the squared Euclidean norm, and the coordinate norm formula gives the original sum of squares. This includes the one-point ambient space in dimension zero.
- **Radial factor.** In dimension $m>0$ the measure on the positive radius has density $r^{2m-1}$. A monomial of total degree $k$ gives radial integral $(k+m-1)!/2$. Its positivity follows from the factorial. For $m=1,k=0$ the radial integral is $1/2$.
- **Angular factor.** The full polar change of variables accepts an arbitrary integrand with values in a real normed space. It thereby applies to the angular-dependent Gaussian moment. It uses Haar measure on the punctured Euclidean space and the product of its actual surface measure with the radial measure. The zero moment fixes the mass of that very surface measure. Its finite positive mass gives the declared probability measure.
- **Normalized moment.** The sphere mean of the squared monomial equals $\bigl(\texttt{hardyMonomialNorm}(a)\bigr)^2=(m-1)!\prod_i a_i!/(|a|+m-1)!$. It equals one for constants in every positive dimension and for every exponent in the disk. The assumption $m>0$ excludes the empty sphere at dimension zero.

The mixed moments of distinct monomials, equality of polynomial inner products, and the unitary from sphere Hardy space to coefficient space require further declarations. This audit covers the 21 M2 declarations listed above.
