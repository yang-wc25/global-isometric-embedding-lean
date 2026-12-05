# Mathematical contract and reuse

One call to `exists_reference_preserving_quadratic_family` selects the
implicit solution ψ with open material, angular and ambient neighborhoods
U, W and X. For p in U and z in W, ψ(p,z) belongs to X, solves R(p,ψ)=0
and reads Ψ(ψ)=z. For any x in X, these same equations characterize the
point ψ(p,z). The reference slice on W equals the given chart and is
analytic there.

The proof chooses a single closed angular ball K of positive radius about
the reference mark inside W. Finite-dimensionality gives its compactness.
The true material Gram coefficient functional is smooth on the supplied
open P, and every G(p) is positive definite there. The open product
(U ∩ P) × W supplies the smooth domain for one use of
`exists_persistent_gram_unit_mixedStress_sublevel_bound`. Each nonzero
original covector quadratic has a nonzero pullback by the given linear
equivalence e, so the reference nonvanishing hypothesis transfers through
the same e.

For every p in the resulting open V₀ ⊆ U ∩ P and every z in W, the actual
normalized covector ν satisfies G(p)(ν)=1. The original mixed-stress pencil
at ν has the same kernel as at ξ=e(1,ψ(p,z)). These two identities come
from `mixedStress_gram_unit_readings`.

Every compact T ⊆ V₀ and every additive Haar measure μ on the model then
have constants C₀, ε > 0 and A > 0, uniform over p ∈ T, original unit
quadratics Q and 0 < t < ε. The measured set lies in the same K and uses
Q(ν(p,z)); its bound is C₀ times t raised to 1/A. The theorem takes the
actual smooth equation and its vertical transversality as inputs. The
physical input inventory is in Handoff.md.
