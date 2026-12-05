# H22/H23: a genuine arithmetic reserve for the fixed quadratic target

Frozen before implementation. Only QuadraticDiophantine.lean, owned by the
original proof direct agent after its existing certificate work; two public
theorems, no new definitions. The independent audit agent has checked the
pinned Mathlib, original Correction/P04 source and live original Q01 work.
No existing q+sqrt2 arithmetic-bound producer was found. Original Q01
Hermite/curl/inverse ownership is unchanged.

## Full signatures

```lean
theorem exists_quadraticSurd_diophantine_bound (q : ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 0 < j → ∀ i : ℤ,
      ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|

theorem exists_uniform_quadratic_shifted_floor {P : Type*}
    (lambdaPlus lambdaMinus : P → ℝ) (q : ℚ) {S : Set P} {c : ℝ}
    (hc : 0 < c) (hminus : ∀ p ∈ S, lambdaMinus p < 0)
    (hfloor : ∀ p ∈ S, c ≤ |lambdaMinus p|)
    (hratio : ∀ p ∈ S, quadraticSurd q = lambdaPlus p / |lambdaMinus p|) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ j : ℕ, 0 < j → ∀ i : ℤ,
        ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|) ∧
      ∀ p ∈ S, ∀ a b : ℕ,
        c * ε / ((a : ℝ) + 1) ^ 2 ≤
          |((a : ℝ) + 1) * lambdaPlus p + ((b : ℝ) + 1) * lambdaMinus p| ∧
        0 < |((a : ℝ) + 1) * lambdaPlus p + ((b : ℝ) + 1) * lambdaMinus p|
```

H22 uses the existing quadraticSurd_irrational and actual integer
quadraticSurd_integral_equation. Form the integer polynomial
C A * X^2 + C B * X + C C; the original positive leading coefficient
makes it nonzero and Polynomial.natDegree_quadratic gives exactly degree2.
Apply Mathlib Liouville.exists_pos_real_of_irrational_root ONCE. For j>0
use its denominator b+1 with b=j-1. With its positive factor K, epsilon=1/K
gives the stronger epsilon/j lower bound for |j alpha-i|, and j>=1 implies
the displayed original Q01 condition epsilon/j^2. No Liouville proof is
reimplemented and irrationality alone is not asserted to suffice.

H23 calls H22 once, so the same positive epsilon precedes all parameters
and both occupations. Apply the existing original
Correction.Phase1.shiftedCurlFloor_of_diophantine at each p, using exactly
the input lambdaPlus/lambdaMinus and fixed quadratic ratio. Replace the
negative magnitude by the supplied lower reserve c using positivity.
The result is the original shifted (a+1,b+1) denominator, with one common
c*epsilon price. It is not a new Hermite operator or inverse construction.

P is any type, S may be empty, and q may be any rational. No positivity of
q+sqrt2 is needed here; physical spectral consumers already have it. There
is no finite-dimensional, topology, smoothness or additional arithmetic
input. The arithmetic constant may depend on q; no uniformity over all
rational q is claimed. H17/H21 supply c, the actual signed values at the
same smooth hitting time, and the ratio identity for a later physical
consumer. This leaf does not claim nonresonance at all times in an interval.

Root reviewed mainc3d6c9fa51784459d99e52f9c9dc6fd025bea538,1344 external
Git blobs, and348 Issue comments through7444410132. Both signatures are
plans only at this freeze; no new compilation or proof is counted.
