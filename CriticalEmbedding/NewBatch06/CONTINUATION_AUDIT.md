# Independent review of the physical columns and ratio bracket

The second group consists of `PhysicalGram`, `ConjugateInertia`, `PhysicalPairRestriction`, `QuadraticRatioBracket`, `SelectedFrame` and the independent `ContinuationChecks` module. The additional physical eigenvalue branch and unique-center consumers are tracked in the subsequent group.

## Frame and signs

The physical phase pairing on any list of columns is T=(XᴴF−FᴴX)/(2i). Thus conjugating both actual column matrices gives −conj(T). Its real part changes sign, its imaginary part is preserved, and the inertia rank test uses the real matrix Re(T) before taking the sign. The position and covector tables in the conclusion use the same sign. `exists_positive_physical_right_pair` takes both physical tables as real linear maps on the right vector space. From the rank-nine test it chooses a single b₂′ equal to b₂ or −b₂. The same b₂′ enters both position and covector tables throughout the positivity conclusion. This is the real-linearity step connecting the sign to the physical direction.

For symmetric H with HX=F, the entrywise imaginary part, extended to complex scalars, is B=(H−Hᴴ)/(2i). Multiplication gives T=XᴴBX. If the graph equation is available only on two selected columns, the same calculation applies on those columns. Positive semidefiniteness of B suffices for the square-root-weighted Gram identity. Symmetry of H cannot be dropped from the identification with its entrywise imaginary part.

A real pair a,c selects a single complex matrix P of two columns. The simultaneous column combinations XP and FP satisfy T(XP,FP)=PᴴT(X,F)P. The extracted Hermitian block takes its real and imaginary readings from this same contraction. In particular, simultaneous column conjugation, selecting a pair within a larger table, and changing the ambient position basis are distinct operations.

## Same-frame interval

The upstream frame theorem supplies a,c₀,c₁ together. The `SelectedFrame` source calls that theorem once and passes the same three witnesses, two positive diagonal readings, cross-orthogonality and three affine readings to the first-batch window. Its assumptions concern existence of a positive subspace and of an independent evaluation, which may lie anywhere in the ambient space. Its conclusion records the spectral window. Applying the quadratic bracket theorem to those witnesses uses the raw readings exported by the upstream frame theorem.

For the quadratic bracket choose l=ε/3 and r=2ε/3 in a noncentral positive window. The mean value theorem gives a strict increase of the actual endpoint values. Selecting a rational q between their translates by −√2 yields α=q+√2. If d is the positive denominator and m the signed numerator of q, the integer polynomial has coefficients d², −2md and m²−2d². Its leading coefficient is strictly positive and α is irrational. Half the smaller distance to the two endpoint values gives one strictly positive margin for both inequalities.

For an arbitrary differentiable real function the bracket uses only positivity of its value and derivative on the open interval. The stronger floor for the actual Gram curve uses continuity of its derivative near the center and the identity R′(0)=2/√d(0). On the closed interval the strict floor is 1/√d(0). The final raw-frame specialization uses d(t)=det(T(t)) through the actual plane discriminant, proves equality of the whole ratio functions, and restricts the endpoint choices to the intersection with the first-batch compatibility window and the nominated outer radius. This gives simultaneous full-plane compatibility, Hermitian positivity and the derivative floor for every t between the selected endpoints.

The mathematical review covers these signatures on the supplied input data. The application to an opened Schur patch still needs the continued physical tables and matching of their curve parameter. The separate positive Lagrangian completion is owned by the original signed-pencils team.

## Physical sign checks

The first strict continuation run checked two concrete theorems using the compiled physical Gram code. The one-column case uses X=[1], F=[i] and gives T=1. Simultaneous conjugation gives T=−1. The two-column case uses H=iI, X with rows (1,i) and (0,1), and F=HX. It proves that the square-root-weighted Gram and the actual phase pairing equal the matrix with rows (1,i) and (−i,2). The command started at 16:56:09 UTC on December 5, 2026, and exited 0 after 3.248 seconds. Both axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. [Two concrete physical checks](logs/attempts/20261205T164755.601359Z-ContinuationChecks.log)

## Complete kernel audit

| Module | Public definitions | Public theorems |
| --- | ---: | ---: |
| PhysicalGram | 2 | 5 |
| ConjugateInertia | 2 | 9 |
| PhysicalPairRestriction | 2 | 4 |
| QuadraticRatioBracket | 1 | 7 |
| SelectedFrame | 0 | 1 |
| ContinuationChecks | 0 | 2 |
| Total | 7 | 28 |

The strict Lean invocation on the final `ContinuationChecks.lean` started at 17:14:14.646789 UTC on December 5, 2026. It exited 0 after 3.078 seconds with warnings treated as errors. The 35 printed signatures and 35 individual transitive axiom reports each match the 35 public source declarations by name, with one entry per declaration in each list. All 35 axiom sets are exactly `propext`, `Classical.choice` and `Quot.sound`; the number with an empty axiom set is zero. A separate source scan found zero occurrences of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in these six Lean files. [Final signatures and axiom reports](logs/attempts/20261205T170352.520184Z-ContinuationChecks.log)

The initial and final SHA-256 for `ContinuationChecks.lean` are both `9a1ccfcab99fa5349beee76e19a8d1c471759f661ad0db8a508960540d6abe47`. The full audit log has SHA-256 `b403a9fa4fb8c5df2357f56e359c36183ca35f37850916764bfe8982f75cbf91`. The distinct production receipt for `QuadraticRatioBracket` and `SelectedFrame` records their direct strict compile and the Lake build of the selected-frame dependency chain. [Production receipt](logs/20261205T165647.455699Z-continuation-consumers/result.json)
