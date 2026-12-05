# Mathematical contract

`exists_persistent_gram_unit_mixedStress_sublevel_bound` first selects an
open material neighborhood U of the reference mark. For every compact
material set T contained in U and every additive Haar measure μ on the
finite-dimensional angular model Z, it produces positive constants B, ε
and a positive integer A. These constants work for every p in T, every
normalized original quadratic Q and every threshold 0 < t < ε. Both the
material and angular compact sets may be empty.

The tested value is Q(ν(p,x)). Here ξ(p,x) = e(1,σ(p,x)) and ν(p,x) is
the normalization of this very covector by the positive square root of
G(p)(ξ(p,x)). The normalization of Q is
`homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1`. The estimate on
the original angular set K is B times t to the power 1/A, expressed with
`ENNReal.ofReal` for the measure comparison.

| Dependency | Use in the proof |
| --- | --- |
| `GramFamily.Smooth` | Joint smoothness of the actual varying Gram-unit covector on the supplied open domain O |
| `GramFamily.Persistence` | One open U and one finite menu, with nonzero angular tests certified from the reference material |
| `QuadraticUnitSphere` | Compact unit sphere in the image of the actual coefficient map, allowing a uniform test over all normalized original quadratics |
| B07 `LocalizedFamily` | Measurable angular slices preserving every tested germ on the open domain |
| B07 `ParametricWitness` | Continuity of each angular directional derivative of the smooth localized family |
| B07 `ParametricBoxes` and `ParametricCover` | Positive-order directional estimates and one compact-cover bound over T times the coefficient sphere |

Analyticity and nonvanishing of every nonzero original quadratic germ
are required at the reference material p₀. For the perturbed materials,
the proof uses the persistent derivative witness and joint smoothness.
An order-zero witness yields a positive value throughout a product
neighborhood. For a positive order, the actual witnessed unit direction
gives the directional box estimate. Equality of the localized function
with the true coefficient reading on U times K returns the result to
the original covectors. The resulting measure is the model Haar measure.
