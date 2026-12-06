# Gaussian measure reuse at the physical-vacuum boundary

This is a source-level handoff for the original Correction Q01.04a/b and Q01.05 owners. It adds no theorem, claim or validation result. T8-D's real Schwartz witness and its historical native failure remain separate from the probability-measure identification below. D02's terminal result is still unknown after transport loss.

## One exact measure identity

Let E = EuclideanSpace ℝ (Fin n), with its usual real Euclidean structure and volume, n any natural number, and m>0. Put

`rho_m(y) = (m / Real.pi) ^ ((n : ℝ) / 2) * Real.exp (-m * ‖y‖^2)`.

The intended identity is an equality of Borel measures on E, between

`volume.withDensity (fun y => ENNReal.ofReal (rho_m(y)))`

and

`ProbabilityTheory.multivariateGaussian 0 (((2*m)^(-1)) • (1 : Matrix (Fin n) (Fin n) ℝ))`.

The exponent is real division, not natural-number division. For n=0 the probability law has mass one on the zero space; assertions indexed by Fin 0 are vacuous. No positive dimension, normalization, covariance or independence hypothesis is needed in this proposed bridge.

The manuscript's normalized whitened vacuum is C_m=(m/pi)^(n/4) exp(i m R[y,y]/2 - m*‖y‖^2/2). Its squared complex norm is exactly rho_m. The real chirp has norm one. Consequently the covariance of these coordinates is (2m)^(-1) I. This Gaussian is the weight used by the Hermite adjoint calculation; the contracted angle/radius sampling distribution elsewhere in the manuscript is a separately specified smooth probability law. [Vacuum and weight, 2643–2658](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2643-L2658) · [Angle/radius law, 2808–2810](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2808-L2810)

## Reuse instead of a second Gaussian construction

All references below use the unchanged Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679. The root independently fetched the five complete sources and checked the relevant declarations.

| Existing declarations | Concrete use |
|---|---|
| GaussianFourier.integrable_cexp_neg_mul_sq_norm_add; integral_rexp_neg_mul_sq_norm | Set b=m and c=0. The first supplies actual integrability; the real integral is (pi/m)^((n : ℝ)/2). Multiply by the positive real normalization to prove mass one and obtain a finite measure instance. |
| GaussianFourier.integral_cexp_neg_mul_sq_norm_add | Set b=(m : ℂ), c=Complex.I and use real-inner-product symmetry. The normalized characteristic function is exp(-‖t‖^2/(4m)). This convention has no 2*pi factor. |
| ProbabilityTheory.charFun_multivariateGaussian; MeasureTheory.Measure.ext_of_charFun | Prove the scalar covariance matrix positive semidefinite, compare the two characteristic functions, and use finite-measure uniqueness on the complete, second-countable Euclidean space. |
| covariance_eval_multivariateGaussian; covarianceBilin_multivariateGaussian | After the same measure equality, read all coordinate covariances or any real linear readings from the existing joint Gaussian. |
| ProbabilityTheory.covarianceBilin_map | For an actual continuous linear map L and the required MemLp id 2 witness, transport the same law: covarianceBilin (mu.map L) u v = covarianceBilin mu (L.adjoint u) (L.adjoint v), for u,v in the target space. |

The intermediate integrability, Borel, mass-one and positive-semidefinite obligations must be discharged from m>0 and finite-dimensional Euclidean structure. The target measure equality does not assume its own covariance or normalization. The bridge itself need not depend on T8-D: existing Gaussian integral theorems already provide the analytic integrability. T8-D's candidate concerns a bundled real isotropic Schwartz Gaussian; its verification is pending. Given such a G with G(y)=exp(-‖y‖^2/2), its squared pullback G(√m • y)^2 gives the unnormalized real density above.

## Direction of whitening

Suppose an actual positive-definite Q and its real symmetric square root S are identified in the same Euclidean coordinates, with Q=S^T S. Whitened coordinates are z=S y. Returning to physical y uses the map T=S^(-1), not S. The existing Haar theorem states

`Measure.map f volume = ENNReal.ofReal (abs ((LinearMap.det f)^(-1))) • volume`

for invertible f. Thus the physical density of T pushed forward from rho_m(z) dz is rho_m(S y) * abs(det S), hence rho_m(S y) * sqrt(det Q). Its covariance is (2m)^(-1) Q^(-1), and the corresponding complex amplitude is multiplied by (det Q)^(1/4). Using the forward map S on bare volume instead gives the reciprocal determinant factor. The square-root identity, actual map, weighted change of variables and physical-column identification remain explicit obligations of the original owner. No smooth family of square roots is inferred merely from a pointwise positive-definite matrix.

## Exact fixed sources

| Mathlib path | Git blob | Relevant declarations |
|---|---|---|
| Analysis/SpecialFunctions/Gaussian/FourierTransform.lean | a42a28e88da15a38e3404e5a91a6d9d778ddb830 | Integrability 268; integrals 316, 330 |
| Probability/Distributions/Gaussian/Multivariate.lean | fabb607694ee9811e18dce7ef94ddd05685f29f0 | Construction 166; covariance 200, 213; characteristic function 236 |
| MeasureTheory/Measure/CharacteristicFunction/Basic.lean | 8642bb731c6c7d7982c045bce1fced92b98765f1 | Convention 130; finite-measure uniqueness 257 |
| MeasureTheory/Measure/Lebesgue/EqHaar.lean | 69112f511f0e5109ae52ee39bfd19ebe80c61933 | map_linearMap_addHaar_eq_smul_addHaar 231 |
| Probability/Moments/CovarianceBilin.lean | f8feae8c82d6102a767f264654933c6ad38d076a | covarianceBilin_map 111 |

[Gaussian integrals](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean) · [Multivariate Gaussian](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Distributions/Gaussian/Multivariate.lean) · [Characteristic functions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean) · [Haar change of variables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean) · [Covariance map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Moments/CovarianceBilin.lean)

The unitary Gaussian multiplication, polynomial density, Parseval/reconstruction, two-way physical Schwartz seminorm estimates and the same physical stress rows are additional original Q01 obligations. A measure identity or a Schwartz vacuum alone does not establish the physical inverse.
