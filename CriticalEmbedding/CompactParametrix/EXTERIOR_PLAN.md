# Actual complex exterior factor: frozen CP14 interfaces

Registered at [Issue 1 comment 7441537606](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441537606). The coordinator checked the complete second-page claim history through 55 comments and B04's Koszul plan before registering this complementary edge. The following CP14a–d definitions and signatures are locally frozen before implementation at 2026-12-05 16:45:17 UTC. CP13's separately frozen character calculation remains independent.

## Reuse boundary

B04 owns its actual `ExteriorNumber`, polynomial Koszul differential and contraction homotopy, and the Hardy homogeneous-degree projections. This packet does not recreate their CAR, Euler identity, polynomial differential, or Hardy operators. Original window 6 owns the specialized Fredholm trace, tensor and parity-direct-sum interfaces. CP14 supplies the finite complex exterior factor's Hilbert coordinates and adjoint equality.

Mathlib's `Analysis.InnerProductSpace.ExteriorPower` at the pinned revision constructs the real exterior inner product; it explicitly leaves the RCLike extension open. Here the paper's fixed space is `ExteriorAlgebra ℂ (Fin m → ℂ)`. We use its actual blade basis and a finite **Euclidean** coordinate space, without adding a global norm or inner-product instance on arbitrary exterior powers. A plain finite Pi space with its sup norm is not used as a Hilbert space.

## CP14a — coordinates and operator transport

Owner: reuse_bridge; file `ExteriorHilbert.lean`.

- `abbrev ExteriorHilbert (m : ℕ) := EuclideanSpace ℂ (Finset (Fin m))`.
- `exteriorBladeBasis (m) : Module.Basis (Finset (Fin m)) ℂ (ExteriorAlgebra ℂ (Fin m → ℂ)) := (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra`.
- `exteriorHilbertEquiv (m) : ExteriorAlgebra ℂ (Fin m → ℂ) ≃ₗ[ℂ] ExteriorHilbert m`, given by the actual basis's `equivFun`, followed by the inverse `WithLp.linearEquiv 2 ℂ _`.
- `exteriorHilbertEquiv_basis (m) (s : Finset (Fin m)) : exteriorHilbertEquiv m (exteriorBladeBasis m s) = EuclideanSpace.single s 1`.
- `exteriorHilbertOperator {m} (A : Module.End ℂ (ExteriorAlgebra ℂ (Fin m → ℂ))) : ExteriorHilbert m →L[ℂ] ExteriorHilbert m`, obtained by conjugating A with the displayed linear equivalence, then using continuity of finite-dimensional linear maps.
- `exteriorHilbertOperator_apply_equiv A ω : exteriorHilbertOperator A (exteriorHilbertEquiv m ω) = exteriorHilbertEquiv m (A ω)`.

The coordinate theorem must describe the actual chosen blade, not a newly postulated orthonormal family. No analytic hypothesis is imposed on the unnormed source algebra.

## CP14b–c — actual creation/contraction matrices

Owner: proof; file `ExteriorMatrix.lean`. Fix `m : ℕ` and `j : Fin m`.

The creation map is the existing Mathlib linear map

`LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)))`.

The contraction is the existing Mathlib map

`CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j)`.

Their algebraic source and target are the same actual exterior algebra. This choice matches B04's coordinate creation/contraction definitions by unfolding; no second abstract family is introduced.

The main signature `exteriorContract_toMatrix_eq_wedge_conjTranspose j` states that the `LinearMap.toMatrix (exteriorBladeBasis m) (exteriorBladeBasis m)` of the actual contraction is the conjugate transpose of the same matrix of the actual creation map.

Fine proof leaves:

1. Contraction kills a blade whose subset does not contain j. Use `CliffordAlgebra.contractLeft_ι_mul` along the actual ordered product.
2. Creation kills a blade already containing j. Use `ExteriorAlgebra.basis_mul_of_not_disjoint`.
3. For a blade omitting j, creation gives the inserted blade with the actual permutation sign from `basis_mul_of_disjoint`.
4. The existing contraction–creation identity applied to the preceding blade gives the reverse deletion with exactly the same sign. This avoids an independent convention for inversion-count signs.
5. These coefficients are real 0, 1 or −1. On the Euclidean coordinate basis, conjugate transposition swaps the same insertion/deletion pair.

The complex inner product is conjugate-linear in its first argument. A later arbitrary-vector variant would therefore require the functional `⟪v, ·⟫`; this packet initially states the coordinate-vector result, where the matrix entries are real.

## CP14d — genuine Hilbert adjoint

Owner: root; file `ExteriorAdjoint.lean`. The main statement is the literal equality

`ContinuousLinearMap.adjoint (exteriorHilbertOperator (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ))))) = exteriorHilbertOperator (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin m → ℂ))) (LinearMap.proj j))`.

It consumes CP14a and CP14c through the actual Euclidean orthonormal basis and Mathlib's matrix/adjoint theorem. It must not assume this equality or substitute a formally defined adjoint for the given contraction.

Before writing this assembly, its two intermediate signatures are fixed: `exteriorHilbertOperator_toMatrix A` identifies the actual transported operator's matrix in `EuclideanSpace.basisFun` with A's matrix in `exteriorBladeBasis`; `exteriorHilbertOperator_adjoint_of_toMatrix A B h` converts an actual equality `toMatrix b b B = (toMatrix b b A).conjTranspose` into the literal transported-operator adjoint equality. The concrete creation/contraction theorem must supply h from CP14c, not assume h as a geometric input.

## Degree compatibility and audit

`ExteriorAlgebra.basis_eq_coe_basis` identifies the qth exterior-power basis, indexed by `Set.powersetCard (Fin m) q`, with the cardinality-q subset of the full blade basis. Orthogonality and the concrete degree inclusion will be specified as a separate fine interface before its implementation; no general completion or total-degree projection is claimed here. In particular B04's Hardy degree projectors remain its own producer.

CP14e is now fixed before its source implementation in root-owned `ExteriorGrades.lean`: `ExteriorDegreeHilbert m q := EuclideanSpace ℂ (Set.powersetCard (Fin m) q)`; the actual degree-q exterior-power basis defines `exteriorDegreeEquiv m q : (⋀[ℂ]^q (Fin m → ℂ)) ≃ₗ[ℂ] ExteriorDegreeHilbert m q`. The map `exteriorDegreeInclusion m q` is a genuine linear isometry into `ExteriorHilbert m`, sending the coordinate indexed by a q-subset to that same full blade coordinate. The commuting-square theorem identifies this inclusion with the actual submodule inclusion of the qth exterior power, and a range theorem identifies exactly its image. Images of distinct degrees have zero inner product. Degree zero and q>m are included without extra assumptions. This adds no Hardy degree projection and no completion/harmonic assertion.

Independent_audit owns `ExteriorHilbertChecks.lean` and `EXTERIOR_AUDIT.md`: check m=0, the empty blade, top-degree creation, both sides of the actual adjoint identity, complex coefficient conjugation, and every public declaration's transitive axioms. Direct strict Lean and explicit Lake checks precede inclusion in a publication allowlist. The genuine Hilbert tensor completion, the same Koszul operator's harmonic kernel, and its Fredholm index remain subsequent obligations.

Implementation refinement after the first CP14e elaboration attempt: Mathlib already
provides `LinearIsometry.piLpExtendByZero` for the finite subtype embedding.
It replaces the proposed reconstruction through `isometryOfOrthonormal` while
preserving every frozen public type and basis law. Its existing single-coordinate
and off-range-zero lemmas provide the actual inclusion and orthogonality. The
first attempt's deterministic type-inference timeout is retained in local CP14 logs;
it is not counted as a successful check.
