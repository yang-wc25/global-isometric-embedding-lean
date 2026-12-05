# Independent mathematical audit of the Hardy commutator

The fixed source is commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
Lines 1675–1708 define the analytic sphere Hardy space as a closed
subspace of complex L². The formal model in this batch uses
`lp (fun _ : Fin m → ℕ => ℂ) 2` and the normalized monomial weights
from lines 1681–1689. Transport to the analytic sphere space still needs
a unitary realizing normalized monomials as its basis and intertwining
multiplication by each coordinate. The scope of each Lean theorem can be
read from its statement in `Commutator.lean` or `Checks.lean`.

## Direct calculation

Write k = |α|, m ≥ 1 and Cⱼₗ = Sⱼ* Sₗ − Sₗ Sⱼ*. The coefficient
of Sⱼ eα on e(α+eⱼ) is the positive square root of (αⱼ+1)/(k+m).
If j ≠ l and αⱼ > 0, both terms of Cⱼₗ send eα to a multiple of
e(α−eⱼ+eₗ), with common numerator √(αⱼ(αₗ+1)) and respective
denominators k+m and k+m−1. For j ≠ l and αⱼ = 0, both terms vanish.
On the diagonal with k > 0 the coefficient is
(αⱼ+1)/(k+m) − αⱼ/(k+m−1). On the constant layer the full formula is
Cⱼₗ e₀ = δⱼₗ e₀/m. In particular m = 1 gives the rank-one projection
onto constants. The source's divisibility test starts with m ≥ 1. At m = 0,
there are no coordinate indices j or l. The multi-index set has one
element. The sphere sum and reciprocal-degree operator each require m > 0.

For k > 0 the off-diagonal numerator is at most k when it is nonzero,
since αⱼ ≥ 1 forces αₗ+1 ≤ k. The diagonal coefficient is between
zero and 1/(k+m), since αⱼ ≤ k ≤ k+m−1. On each degree there is at
most one nonzero output per input and one nonzero input per output.
This gives the same operator norm bound on each homogeneous component.
An alternative proof, used in the Lean implementation, rewrites the
two coefficients as the single bounded-operator identity

$$
 C_{jl}=(\delta_{jl} I-S_lS_j^*)D,\qquad
 D e_\alpha=(|\alpha|+m)^{-1}e_\alpha.
$$

The truncation of D through degree K has finite rank because each
coordinate of a retained multi-index is bounded by K. Its operator
norm error is at most 1/(K+1+m). Composition of a bounded map with
this compact D proves the claimed compactness.

## Downstream checks on the written argument

1. Lines 1698–1708 follow from the Toeplitz pairing on the holomorphic
   polynomial domain and closure in operator norm. For finite matrices
   the coefficient products retain their original order. Uniform
   approximation on the sphere is needed for continuous symbols.
2. Lines 1710–1738 compute the equivariant index on the two eigenspaces
   of the involution. Kernel and cokernel are finite-dimensional by
   the parametrix modulo compact operators. Tensoring with a finite
   representation preserves Fredholmness.
3. Lines 1740–1751 use the exact identity Σⱼ Sⱼ* Sⱼ = I on the
   normalized basis. Reordering the shifts in D² introduces compact
   terms, which yields a Fredholm parametrix for the parity operator.
4. At lines 1753–1765 the polynomial homotopy Σⱼ ∂ⱼ ⊗ (eⱼ ∧ ·)
   acts on the finite-dimensional blocks of total degree k+q. On each
   positive block the anticommutator equals (k+q)I. The bounded
   orthogonal projections onto these blocks detect every harmonic
   vector in the completion. The sole zero-degree block is a copy
   of the trivial representation in even parity.
5. At lines 1767–1784 the alternating exterior sum is
   (1−ε)ᵐ, and its character at the nonidentity involution is 2ᵐ.
   The source and target representations contribute −2N to the
   character difference, giving the stated divisibility. In the disk
   check m=N=1, take U(z)=z from the sign representation to the
   trivial representation. Its Toeplitz operator has no kernel and
   a one-dimensional trivial cokernel, so its equivariant index is
   −1 and the character equality reads −2 = 2(−1).

The independent calculation found no mathematical contradiction in this
chain. The Hardy-space identification, Toeplitz calculus, Fredholm index,
Koszul computation, bundle obstruction, and downstream assembly of
Theorem 1 each require separate Lean evidence.

## Ordered scalar and matrix symbols

For scalar coordinate words write N(β,α) = (S^β)* S^α. Taking an adjoint
reverses the word. The individual holomorphic shifts commute exactly, so
their adjoints also commute exactly. In N(β,α)N(δ,γ) the sole reordering
that costs a compact term moves S^α past (S^δ)*. The corresponding
commutator is the negative of the convention in the Hardy coefficient
calculation. Compactness survives this sign. A disk test distinguishes
the two actual operator errors. For the ordered pair z, conjugate(z),
the error from the normal form is the negative of the projection onto
constants. In the reverse order the error vanishes exactly.

An operator block matrix acts from the J-indexed product to the I-indexed
product by summing its row against the input column. Hence the physical
order in a term of its composite is A(a)ᵢⱼ B(b)ⱼₖ. Summing over j
gives the matrix product A(a) B(b), including for rectangular matrices.
In the first packet, MatrixBlocks.lean proves the finite block-composition
law, and H5Audit.lean evaluates the corresponding pointwise symbol as
conjugate(z^β)z^α. Compactness of the full finite-polynomial product
error is a separate downstream theorem. Multiplicativity of coordinate words
and the distributive law for rectangular complex matrices identify the
evaluated coefficients with the ordered symbol product on every z. Empty
finite sums are allowed. Identification with compression of multiplication
on the analytic sphere Hardy space still requires the unitary and
integration results described above.
