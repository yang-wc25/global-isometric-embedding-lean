# B04.K1–K2: polynomial algebra inside the Koszul argument

This plan precedes implementation. Claim: Issue 1 comment `7441344793`.
The fixed mathematical source is the same commit and TeX blob as
`DEPENDENCIES.md`, lines 1740–1759. Original window 6 retains P02, its actual
Fredholm and index producers, and the real-pencil theorem. B03 retains its
single-sided compact-error and actual kernel/cokernel restriction bridges.

## Reuse and boundary

Use the existing pinned Mathlib. `ExteriorAlgebra R V` is its actual zero-form
Clifford algebra; use `CliffordAlgebra.contractLeft`,
`contractLeft_ι_mul`, `contractLeft_contractLeft`, and `contractLeft_comm`.
Use `ExteriorAlgebra.ι_add_mul_swap` for creation anticommutation.
Use the actual `MvPolynomial.pderiv` and `X_mul_pderiv_monomial`, and the
existing `TensorProduct.map`. Do not introduce a new abstract exterior algebra,
an asserted CAR relation, an Euler-law hypothesis, or an alternate polynomial
type whose identification is left implicit.

The graph is `Mathlib actual contraction/creation -> K1 -> K2`, with the
actual polynomial derivative and tensor maps as separate inputs to K2.
The names below are the intended local API; any elaboration-driven renaming
must preserve these exact mathematical inputs and outputs.

## K1: exterior number operator

Owner: the existing proof agent. File: `ExteriorNumber.lean`.

For `m : ℕ`, set `V := Fin m → ℂ`, `Λ := ExteriorAlgebra ℂ V`.
The coordinate vector is `e j := Pi.single j 1`, and the coordinate functional
is `LinearMap.proj j`. The operators are actual linear endomorphisms of Λ:

```text
create j ω   = ExteriorAlgebra.ι ℂ (e j) * ω
contract j  = CliffordAlgebra.contractLeft
                (Q := (0 : QuadraticForm ℂ V)) (LinearMap.proj j)
number      = ∑ j, (create j).comp (contract j)
blade []    = 1
blade (j::I)= create j (blade I)
```

Required producer statements:

```text
number (ExteriorAlgebra.ι ℂ v * ω)
  = ExteriorAlgebra.ι ℂ v * ω + ExteriorAlgebra.ι ℂ v * number ω
number (blade I) = (I.length : ℂ) • blade I
```

The second theorem includes repeated coordinates and the empty list, rather
than assuming linear independence. A homogeneous-submodule version may be
derived from Mathlib's actual exterior grading, if useful; it is not an
extra hypothesis on the blade theorem. Coordinate CAR and square-zero helpers
should be thin specializations of Mathlib, only where K2 needs their exact API.

## K2: polynomial Koszul differential and homotopy

Owner: the existing reuse/definitions agent after the H5 matrix consumer.
File: `PolynomialKoszul.lean`.

Let `P := MvPolynomial (Fin m) ℂ` and `C := P ⊗[ℂ] Λ`. Let `mulX j`
be actual multiplication by `MvPolynomial.X j` as a linear map. Define:

```text
delta    : C →ₗ[ℂ] C := ∑ j, TensorProduct.map (mulX j) (contract j)
homotopy : C →ₗ[ℂ] C := ∑ j, TensorProduct.map (pderiv j) (create j)
```

Prove `delta.comp delta = 0`. For every actual exponent
`α : Fin m →₀ ℕ`, coefficient `c : ℂ`, and coordinate list `I`, prove:

```text
(delta.comp homotopy + homotopy.comp delta)
    (MvPolynomial.monomial α c ⊗ₜ[ℂ] blade I)
  = ((α.sum fun _ a => a) + I.length : ℂ) •
      (MvPolynomial.monomial α c ⊗ₜ[ℂ] blade I)
```

Equivalently, first prove the same actual endomorphism equals the polynomial
Euler endomorphism tensored with identity plus identity tensored with K1's
number operator. Preserve multiplication order in every tensor composite.
Both zero polynomial degree and zero exterior degree are covered. The finite
dimension `m=0` is allowed in these algebraic statements.

## Separate open analytic edges

These statements do not yet identify this algebraic complex with the completed
Hardy coefficient space tensored with a complex Hilbert exterior space.
That transport needs the actual monomial normalization, an actual orthonormal
complex exterior basis, and the adjoint relation. Invariance and completeness
of the finite total-degree projections, harmonic-kernel detection, the bounded
operator square modulo compacts, and the equivariant index still require
separate proofs. The polynomial homotopy is not claimed to be bounded on the
whole completion. The alternative multidegree calculation in the independent
audit is a mathematical check, not a second parallel implementation.

Every new source must be strictly compiled and have its exported declarations
checked with `#print axioms`. Publish only from this owned prefix, after the
needed imports are published at a fixed revision and the readback is verified.

## K2b: actual positive total-degree primitives

Refinement registered at Issue 1 comment `7442152057`, after the K2 proof and
before implementation. Root owns `HomogeneousKoszul.lean`. Define the actual
submodule spanned by `monomial α c ⊗ coordinateBlade I` with
`α.sum (fun _ a => a) + I.length = d`. K2's already proved homotopy identity
extends to this entire submodule by linearity. Prove the actual homotopy
preserves that submodule using the actual polynomial derivative formula, then
for `d > 0` and `delta x = 0` give the explicit primitive `(d : ℂ)⁻¹ • s x`,
inside the same submodule. No homotopy law, exactness, or boundedness is an
input. This is an algebraic result; finite-dimensional Hilbert decomposition,
projection completeness, and the completed harmonic-kernel claim remain open.

Dependency edges: `PolynomialKoszul -> HomogeneousKoszul`; normalization
`N1 -> N2 -> N3` is a separate route for the subsequent actual transport.
