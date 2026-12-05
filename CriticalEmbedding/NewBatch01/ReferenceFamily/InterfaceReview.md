# Reference-preserving implicit chart

This static review covers the two candidates `Chart.lean` and `Quadratic.lean`.
An independent Lean build of these sources has yet to run.

## Derivative at the marked point

Write `x₀ = σ₀ z₀`, `T = Dₓ R(p₀,x₀)`,
`P = DΨ(x₀)`, and `A = Dσ₀(z₀)`. Differentiating the reference equation
and the readout identity as germs at z₀ gives `T A = 0` and `P A = id`.
For any target pair (f,z), surjectivity of T gives u with T u = f. The vector
`u + A(z − P u)` then maps to (f,z) under (T,P). The equality of finite
dimensions makes this map injective as well, giving a genuine continuous
linear equivalence. The argument includes zero-dimensional F or Z.

The partial derivative with respect to x of the actual equation
`Φ((p,z),x) = (R(p,x), Ψ x − z)` is exactly (T,P) at the mark. The
implicit function theorem selects one map ψ from this equation, and the
published smooth implicit-branch result provides joint smoothness near
(p₀,z₀) for that same ψ. Angular analyticity of the reference chart and
local angular readout suffices. The varying equation R is assumed jointly
smooth on its supplied open domain.

## Common neighborhoods and uniqueness

The construction first selects X inside both the ambient-domain neighborhood
and the implicit uniqueness neighborhood. It shrinks the material and angular
parameter sets U and W so that U × X is contained in the supplied domain
and ψ maps U × W into X. All three sets are open and contain their respective
marked points. For p in U, z in W and x in X, the equations R(p,x) = 0 and
Ψ(x) = z together hold exactly when ψ(p,z) = x. The zero and readout equations
and joint smoothness therefore hold throughout this single product neighborhood.
The uniqueness assertion applies to solutions in X whose readout is the
specified z in W.

Near z₀ the original σ₀(z) solves the two same equations at p₀. Applying local
uniqueness to the continuous map z ↦ ((p₀,z),σ₀(z)) identifies ψ(p₀,z) with
σ₀(z) on a common open W. Openness gives equality of germs at every z in W.
The reference slice of ψ is consequently analytic at every such z. There is
no uniform convergence-radius assertion or analyticity assumption on later
material slices.

The quadratic theorem chooses this family once and replaces W by its
intersection with the prescribed open quadratic-detection region B.
The material neighborhood, ambient neighborhood, ψ and Ψ remain the
selected witnesses. For each original homogeneous quadratic Q, equality on
the open reference neighborhood identifies the germs of Q(1,ψ(p₀,−)) and
Q(1,σ₀(−)). The genuine nonvanishing certificate supplied for the reference
chart transfers to the produced reference slice.

## Necessity of the equation-level surjectivity check

Take real coordinates (t,y), the reference point (0,0), R(t,y) = t²,
σ₀(z) = (0,z), and Ψ(t,y) = y. An arbitrary material variable can be
included by keeping R independent of it. The zero set is the smooth
coordinate line t = 0. The two reference germ equations hold exactly,
the given chart has a split derivative, and the model dimensions satisfy
2 = 1 + 1. Nevertheless the differential of R at (0,0) is the zero map
to ℝ and fails surjectivity. The paired derivative of (R,Ψ) likewise
misses every target with nonzero first coordinate.

This example refutes the inference of surjectivity of the *chosen defining
equation* from its smooth zero set and reference chart. The example itself
even admits a smooth parametrization. It neither contradicts the stated
conditional Lean theorem nor supplies a counterexample to the paper.
A parameter-dependent variant shows why an unconditional persistence conclusion
would also fail. Take R(p,(t,y)) = t² − p and p₀ = 0, with the same σ₀ and Ψ.
Its reference data and dimension count are identical. Every open material
neighborhood of 0 contains negative p, at which the real equation t² = p has
no solution. Thus these remaining AH18a hypotheses alone cannot supply its
claimed common material neighborhood. This variant concerns the general
implicit-chart interface alone.

The corresponding independence persists under the additional quadratic
hypothesis of AH18b. Choose σ₀(z) = (z³,z), Ψ(t,y) = y and
R(p,(t,y)) = (t − y³)² − p, with p₀ = z₀ = 0. A homogeneous real
quadratic in three variables has six coefficients. Substitution at
(1,z³,z) gives six monomials with distinct exponents 0,1,2,3,4,6.
A nonzero quadratic therefore gives a nonzero polynomial, which cannot
vanish on an interval about any angular mark. The reference chart has
the required nonzero germs throughout ℝ. The differential of R with
respect to (t,y) still vanishes at the mark and no solution exists for
p < 0. Even the complete reference quadratic certificate cannot replace
the surjective normal differential in the persistence conclusion.

For the original physical pencil, identifying the actual zero set with
corank two and verifying the actual normal differential remain obligations
of the corresponding Schur construction. A proof about the same set as
a point set cannot by itself certify that differential.
