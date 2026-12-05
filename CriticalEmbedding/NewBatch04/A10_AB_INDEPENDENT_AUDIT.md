# Independent audit of the antipodal Hardy pullback

`SphereAntipodalPullback.lean` has SHA-256 `97098f34a2b76ea2084b4529da430f6980e615ae674ca144fd138502df0a5729` and four public declarations. The all-minus-one phase rotation is the actual negation on the sphere. The published rotation invariance therefore gives preservation of the normalized sphere measure. The resulting L² pullback is a complex-linear isometry with the expected almost-everywhere representative. Applying the representative formula twice is justified by transporting its exceptional set through the measure-preserving map. This proves involutivity on L² equivalence classes.

`SphereHardyAntipodal.lean` has SHA-256 `10ee907996c7f089e21d8d0cdd4a79c61c2ef7e11112d37d07b0ee49a52f41f0` and three public declarations. On a normalized coefficient single, the inverse sphere unitary is represented by a polynomial monomial whose coefficient is divided by the actual positive monomial norm. Pullback multiplies its value by the sign of the total exponent degree. Continuous-linear-map extensionality on singles identifies the two maps on the entire Hardy coefficient space. This proves that ambient pullback preserves the true closed Hardy subspace and that its actual restriction intertwines with the existing Hardy degree sign under the same unitary. Both files take the positive-dimensional hypothesis used by the sphere measure. Commutation of the Toeplitz compression with antipodal symbol change is a separate assertion.

| Receipt | Exit | Tracked files | Raw SHA-256 |
|---|---:|---:|---|
| `a10a-pullback-01` | 0 | 9 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `a10a-build-01` | 0 | 10 | `65c779dc0d83723403b07001bd6dffe61c5e6adde99bfcd4ff5a820d9a13241a` |
| `a10a-axioms-01` | 0 | 10 | `32bffa32aa3c40fb1d35cc0424c75a8fee8f2e928e6515b38e63a76818b802b5` |
| `a10b-hardy-02` | 0 | 18 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `a10b-build-01` | 0 | 19 | `28161cef038f5d4920d23d8d9589400b94b430726d1df160e75bf47bca7cd86f` |
| `a10b-axioms-01` | 0 | 19 | `be1d4e2dae36c6135dfb8d2834d5bac03fbc5586cc6012631ca1b286b334cc64` |

The Lake builds completed 2897 and 3150 jobs. I recomputed all six successful receipts' log hashes and tracked source digests. The source, target lists, queries and native outputs agree on precisely four plus three names, all with the three standard axioms. The first strict attempt at the Hardy restriction exited one and is retained. Neither source imports the B03 generic pullback-multiplication theorem.
