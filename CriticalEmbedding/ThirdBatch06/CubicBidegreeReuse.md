# Bidegree of the actual cubic witness polynomial

The native predicate `MvPolynomial.IsWeightedHomogeneous` accepts weights in **any additive commutative monoid**. Taking that monoid to be `ℕ × ℕ` represents the two block degrees in one statement. For the existing variable type, the following is the candidate conclusion with the binders of `cubicWitnessPolynomial` in scope.

```lean
MvPolynomial.IsWeightedHomogeneous
  (Sum.elim (fun _ : ρ × β => ((1, 0) : ℕ × ℕ))
    (fun _ : ρ × (ρ × ν) => (0, 1)))
  (cubicWitnessPolynomial ρ b F q e m j) (2, 1)
```

Here `β` indexes the fixed basis of the row space. The left summand contains coordinates of the common row table `A`; the right summand contains the entries of the same row-first `Λ`. The basis, observation map, unmasked scores, observation functionals and mask are fixed. Thus each monomial having nonzero coefficient has precisely two factors from the row block, counted with multiplicity, and one from the witness block. This concerns the formal polynomial over the given field, including finite fields. It allows a zero mask, zero reading, cancellation, and empty index types. No definition of a new grading or degree function is needed. [CubicPolynomial blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/74a82624c2c166d37011e7518f60aab671e68fda/CriticalEmbedding/ThirdBatch06/CubicPolynomialBlueprint.md)

## Pinned Mathlib declarations

All names below are in `MvPolynomial` unless qualified otherwise. These declarations are in `Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous`, which would have to be available to a consumer of this statement. [Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L122)

| Declaration | Exact role in the candidate conclusion |
| --- | --- |
| `IsWeightedHomogeneous w φ n` (line 122) | Means `∀ ⦃d⦄, φ.coeff d ≠ 0 → Finsupp.weight w d = n`. The exponent weights in the product monoid add componentwise. |
| `isWeightedHomogeneous_C w r`, `isWeightedHomogeneous_X K w i` (203, 224) | A coefficient has weight zero and the variable `X i` has weight `w i`. |
| `IsWeightedHomogeneous.C_mul`, `IsWeightedHomogeneous.sum` (294, 284) | Multiplying a variable by a fixed coefficient preserves its degree. Sums of terms of the same weight retain that weight, including empty sums. Each of the two row-reading sums has weight `(1,0)`. |
| `IsWeightedHomogeneous.mul` (290) | Adds the degrees of two factors. The two row forms and final witness variable give `(1,0) + (1,0) + (0,1) = (2,1)`. The single mask factor contributes zero weight. |
| `IsWeightedHomogeneous.coeff_eq_zero` (235) | Gives an actual zero coefficient for every exponent vector whose weight differs from `(2,1)`. |
| `isWeightedHomogeneous_zero K w n`, `IsWeightedHomogeneous.weighted_total_degree` (210, 322) | Zero is homogeneous of every weight. With `φ ≠ 0` the second theorem gives `weightedTotalDegree' w φ = ↑n` in `WithBot (ℕ × ℕ)`. For zero the primed degree is bottom. |

`Finsupp.weight_apply` computes the sum of exponent multiples of the variable weights. `MvPolynomial.IsHomogeneous φ n` uses the single constant weight one and therefore records only the sum of the two degrees. The existing `totalDegree_cubicWitnessPolynomial` conclusion in the first-stage blueprint is the upper bound three; a maximum equal to three for a given label would require a nonzero polynomial there. [Mathlib/Data/Finsupp/Weight.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Finsupp/Weight.lean) · [Mathlib/RingTheory/MvPolynomial/Homogeneous.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L46)

## Existing consumers and overlap

For the projective witness zero equation alone, the earlier CubicTensor specification gives a more direct input. At fixed `A`, `cubicWitness_eq_transpose_mulVec` identifies the witness with the ordinary matrix transpose applied to `Function.uncurry Λ`. Its `mulVecLin` is linear, so a nonzero global rescaling of the witness preserves its zero equation without a polynomial grading argument. The pair-valued weight additionally records the simultaneous quadratic dependence on the actual row table. [CubicTensor blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/74a82624c2c166d37011e7518f60aab671e68fda/CriticalEmbedding/ThirdBatch06/CubicTensorBlueprint.md)

The local ThirdBatch06 declarations, blueprints, DAG and intake ledger were checked first, followed by the target directories at main `74a82624c2c166d37011e7518f60aab671e68fda` and Issue #1 through comment `7462519288` (737 comments). B07's scaled radial sublevel work bounds two degrees of a nested polynomial on a rectangle. B10's substitution result concerns total degree after multivariate substitution. The original P02 exterior-algebra grading concerns exterior powers. No matching registration for the two variable blocks of this specific `cubicWitnessPolynomial` was found in the inspected sources and ledger. [B07 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443866406) · [B10 substitution registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445192398)

The registered CP blueprint has SHA-256 `6db43c28256541bc733144b538c5bf51349514d70e5a9898fe2c77c7405a2bc2`. The local production candidate inspected has SHA-256 `759abbf5d1edb299338c860c3e983b567dae382f24f34b81e0c3c7542e50dbbe`. The exact CP specialization above is a source-level adaptation. This review ran zero native Lean commands, added no Lean bodies, and registered no node.
