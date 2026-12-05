# Independent audit of the fourth packet

The fourth packet contains 48 distinct public declarations in seven
producer modules. I compared four inventories in order: the names of
the declarations in the actual module sources, the combined list from
the three module-specific native audits, the queries in
SphereKoszulAxioms.lean, and SPHERE_KOSZUL_AXIOM_TARGETS.json. All four
are identical. The three module-specific native receipts and the fresh
combined native output report exactly `propext`, `Classical.choice`
and `Quot.sound` for each of the 48 declarations. The combined Lake build
passed. I independently verified the raw log SHA-256 and the tracked
source SHA-256 values against the before-and-after records and the
current source files for both commands.

| Combined receipt | Result | Time | Tracked inputs | Raw log SHA-256 |
|---|---|---:|---:|---|
| sphere-koszul-build01 | Explicit Lake build completed 3174 jobs, exit 0 | 8.708 s | 21 | `93cebb08867065d46124e8c0bf75dff5263390c71765161e28a4ff2c66723809` |
| sphere-koszul-axioms01 | 48 native queries in the exact manifest order, exit 0 | 2.270 s | 22 | `47258818bccaff1c15dbcc090657df181a06bbac99cd90345d4d7cec62d4a6a8` |

| Producer | Names | What the endpoint establishes |
|---|---:|---|
| ComplexAmbientHaar | 7 | Pushforward of product complex Lebesgue measure to actual Euclidean coordinates and the transported Gaussian moment |
| RadialGaussianMoments | 3 | Positive radial moments under the actual polar density, including the zero-exponent value |
| SphereMonomialMoments | 11 | Full polar change of variables, true normalized sphere probability and squared monomial moments |
| SphereRotations | 6 | Preservation of that same probability by independent coordinate phases |
| SphereMonomialOrthogonality | 6 | Integrability of mixed monomials, vanishing for distinct exponents and their complete Gram formula |
| NormalizedKoszulAlgebra | 1 | Square zero for the actual shift–contraction differential on its full algebraic tensor domain |
| HilbertKoszul | 14 | Its bounded transport to the complete tensor with finite exterior factor, the actual Hilbert adjoint and self-adjoint Dirac operator |

## Objects and boundary cases

M2a pushes the ordinary finite product measure forward along the
complex-linear change of coordinates into the Euclidean norm. In that
norm the squared radius is the sum of the squared moduli of coordinates.
For positive complex dimension \(m\), M2b's density contributes
\(r^{2m-1}\). M2c separates the full angular monomial from its radial
factor and divides by the surface mass computed from the constant
monomial. M3 uses exactly the resulting `complexSphereProbability hm`.
The only scalar in the rotation argument is the common Haar scaling on
both sides. The off-diagonal integral has order \(\phi_b\overline{\phi_a}\),
matching the complex inner product convention. When \(m=1\) every
diagonal monomial has squared norm one; the distinct powers remain
orthogonal. At \(m=0\) the ambient Gaussian integral is one and the sphere
is empty. The sphere probability and Gram statements require \(m>0\).

K5 uses `HardySpace m ⊗[ℂ] CP.ExteriorHilbert m` with its actual
Mathlib inner product. The CP14 exterior operator transports B04's
original `exteriorContract j` and `exteriorCreate j` to the same blade
coordinates. CP15 proves completeness with this finite Euclidean right
factor. The six pinned B03 producer/check files match, by full content
and Git blob, immutable commit
`551883148319e1b8760d36deb85f3b2c50b9b72f`. The linear equivalence
`hardyKoszulEquiv m` changes only the exterior factor. The proven
intertwining therefore carries the N3 polynomial map into the very same
bounded differential used to compute the Hilbert adjoint. All Hardy
coefficient vectors are allowed, and zero variables give a zero
differential and Dirac operator.

The individual audits and source/log checksums are in M2_INDEPENDENT_AUDIT.md,
M3_INDEPENDENT_AUDIT.md and K5_INDEPENDENT_AUDIT.md. The 48 targets stop
before the sphere Hardy unitary, the exact compact square error,
the full harmonic kernel and equivariant index. None of those later
proofs is a premise of the statements above. The global embedding
theorem remains open.
