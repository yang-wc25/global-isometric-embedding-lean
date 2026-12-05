# Independent release audit of H5 polynomial multiplication

The source is the fixed manuscript, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1698–1705. The
three H5 modules implement multiplication of finite polynomial
operators in the normalized monomial coefficient space. The bounded
operators and compact errors act on the complete spaces.

## Public inputs and conclusions

For lists of antiholomorphic and holomorphic indices, write
N(β,α)=(S^β)* S^α. The scalar finite theorem takes two finite supports,
two complex coefficient families and four families of coordinate lists.
It proves compactness of the difference between the actual operator
product and the double sum of normal monomials with coefficients cᵢdⱼ.
Its proof uses the compactness of the actual pair [Sⱼ*,Sᵢ] already
proved in H4. The order reversal in taking the adjoint of a word is
accounted for, and the same-kind coordinate shifts commute exactly.
The disk checks in the core distinguish the errors −P₀ and zero for
the two orders z, conjugate(z) and conjugate(z), z.

The matrix theorem takes finite row, intermediate and column types
I, J and K, finite polynomial supports and coefficients Aₐ : I×J
and Bᵦ : J×K over ℂ. The composite maps the K-indexed product of
Hardy spaces into the I-indexed product. Its output entry (i,k)
contains Σⱼ Aₐ(i,j)Bᵦ(j,k), multiplied by N(βₐ++δᵦ,αₐ++γᵦ).
Complex scalars commute with the scalar Hardy operators. The matrices
keep their original left-to-right order. The separate core theorem
matrixSymbolValue_mul shows that these same normal-form coefficients
evaluate to F(z)G(z) at every point z.

Neither finite endpoint assumes a compact error, a pencil, invertibility
or a positivity condition. The generic congruence and norm-limit
lemmas declare their compactness or convergence hypotheses explicitly.
Application of the matrix entrywise compactness lemma discharges every
entry obligation using the proved scalar theorem. The matrix result
uses the ordinary finite product topology, sufficient for the stated
compactness. The present multiplicative norm-limit lemma is stated for endomorphisms
of one complete space. A later rectangular continuous-symbol application
needs compatible source and target identifications or a rectangular
limit argument. Passage to general continuous symbols also needs the
analytic Hardy realization and the uniform-symbol-to-operator estimate.

## Empty supports, indices and zero coordinates

With m=0, Fin 0 has no indices. Every coordinate word is empty, so
its normal operator is identity. The scalar finite product then has
zero error. Matrices reduce to the ordinary constant matrix product.
For m>0 the same normal identity applies to an empty word, while a
polynomial with empty support evaluates to the zero operator. Neither
support nor any matrix type has a nonemptiness hypothesis. An empty
middle index type makes the matrix product a sum over the empty set;
an empty row or column type gives a zero-dimensional codomain or
domain. These algebraic conclusions at m=0 do not invoke a sphere
Hardy model of complex dimension zero.

## Import and receipt audit

All three files are legacy Lean modules. CompactCongruence imports
CriticalEmbedding.SignedPencils.P02.CompactCommutators, whose pinned
repository commit is `6625cb0f0b998ada37c46741b9f28c1e6d3fa75f` and
whose locally recomputed Git blob is `bbdaf2cf120212bf3e0d43ac19f96f61741ce115`.
That upstream source imports only Mathlib. The B04 adapter directly
uses its compact commutator predicate, symmetry, product, list product
and multiplicative norm-limit theorems. MonomialToeplitz imports this
adapter, HardyWords and Commutator. MatrixPolynomial imports
MonomialToeplitz and MatrixBlocks. Hence an audit file in legacy format
importing MatrixPolynomial sees the entire chain. The first packet's
module-style All and Axioms remain valid independent consumers of its
own eleven modules.

The stored strict direct Lean runs have exit code zero, and each
source hash recorded after the run equals the hash of the reviewed file.

| Module | Public declarations | Strict run |
|---|---:|---|
| CompactCongruence | 20 | congruence-adapter02 |
| MonomialToeplitz | 3 | h5b-monomial-03 |
| MatrixPolynomial | 2 | matrixpoly-strict01 |

The 25 named public declarations comprise 22 theorems, two definitions
and one abbreviation. The legacy H5Axioms source was compared against all three
source declaration lists. Its 25 targets are unique and match exactly. This packet does not use the B03
exterior-action or exterior-trace modules.
