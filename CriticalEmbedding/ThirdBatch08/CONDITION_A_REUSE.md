# From a sampled ratio to the existing shifted curl bound

At a selected site, let `r` be the actual spectral ratio, `ε` the tolerance used for sampling, and `R` the integer radius of the certified ratio interval. The arithmetic output of T8-A feeds the original predicate `CriticalEmbedding.Correction.Phase1.DiophantineRatio ε r`. Keeping the same site and tolerance allows the original coefficient division to consume the result directly. [Manuscript, condition (A) and curl inversion](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2681-L2711) · [Manuscript, sampling exclusion](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2846-L2851)

## The event and its complement

The existing definition takes its arguments in the order **tolerance, ratio**. [Original definition](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Correction/Phase1/InterfaceChecks.lean#L65-L76)

```lean
def DiophantineRatio (ε r : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * r - (i : ℝ)|
```

| Input | Exact interpretation |
|---|---|
| `r ∈ boundedRatioBadSet R ε` | `r ∈ Set.Icc (-(R : ℝ)) R ∧ ¬ DiophantineRatio ε r`. |
| `r ∈ Set.Icc (-(R : ℝ)) R` | Under this range certificate, `r ∉ boundedRatioBadSet R ε ↔ DiophantineRatio ε r`. Outside the interval the complement contains every ratio. |
| The full failure event of a scalar observation `f` | At each source point `p`, the statement that some positive `j` and integer `i` give a strict failure at `f p` is equivalent to `¬ DiophantineRatio ε (f p)`. If the range is known almost everywhere under a specified law, this full event agrees almost everywhere under that law with the preimage of the bounded bad set. |

For the pointwise forward implication, fix `j>0` and `i`. A strict failure at those indices, paired with the range certificate, would place the same ratio in the bounded bad set. Conversely, a bad-set witness supplies indices that contradict the existing universal lower bound. These equivalences hold for every real `ε`. The volume estimate uses `0 ≤ ε ≤ 1`, and the downstream inverse uses `0 < ε`.

## Original consumers

All names in this table are in `CriticalEmbedding.Correction.Phase1`.

| Public declaration | Data consumed and conclusion |
|---|---|
| [`shiftedCurlFloor_of_diophantine`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Correction/Phase1/AlgebraChecks.lean#L27-L51) | At ℝ, the displayed `hA` hypothesis is definitionally equal to `DiophantineRatio ε r`. The other hypotheses are `0 < ε`, `λminus < 0`, and `r = λplus / abs λminus`. Its first conclusion is definitionally equal to `ShiftedCurlFloor ε λplus λminus`. The second gives positivity of the absolute shifted denominator for each `p,q : ℕ`. The proof evaluates (A) at `j=p+1`, `i=q+1`. |
| [`occupationDivision_spec` and `occupationDivision_weighted_square_sum`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Correction/Phase1/OccupationDivisionChecks.lean#L92-L140) | Both consume the same expanded `hA`, `m≠0`, `0<ε`, `λminus<0`, the ratio identity, and `p a ≤ degree a` for each coefficient. The inverse uses `occupationCurlMultiplier`, including `I*m` and both occupation shifts. The coefficient norm price is `(|m| * (abs λminus * ε))⁻¹` times two powers of `1+degree`. The weighted-square-sum theorem uses this same operator with its stated input summability. |
| [`physicalCurl_finiteDiagonalCurlInverse`](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Correction/Phase1/HermiteFiniteCurlInverse.lean#L59-L75) | For the finite polynomial branch, the theorem takes a positive carrier, the actual diagonal-matrix identity for the supplied rows, and nonvanishing on every occupation up to the cutoff. Applying the sampled scalar floor to this branch still requires identifying the two active eigenvalues, spectator slots, and displayed diagonal matrix. |

For a family of sampled sites, uniform inverse estimates require a common positive lower bound for `abs λminus`, a lower bound for `abs m` on the carrier menu, and the common positive tolerance. Pointwise negativity yields the sign needed at each site; compactness or another original geometric estimate must provide a uniform spectral margin. The quantified reconstruction on physical Schwartz functions, including comparison with occupation grades, is a further obligation.

Q02.03's `failureA`, Q02.05's `conditionA` and `one_sample_both_widths`, Q03.05's `GoodSample`, and Q01.05's `pure_two_row_schwartz` occur as proposed interfaces in the blueprint. The 26 canonical Correction Lean sources contain the named scalar predicate, floor theorem, coefficient inverse and finite polynomial operators above. The original owners retain the actual label laws, mixed-event simultaneous selection and the full physical Schwartz solver. An integration module needing the named predicate may import `CriticalEmbedding.Correction.Phase1.InterfaceChecks` locally. T8-A's scalar volume producer needs only its Mathlib imports. [Original blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d168aac74c00c613596481203a011b8d9bff09c8/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L42-L87)

## Source identity

The intake commit is `d168aac74c00c613596481203a011b8d9bff09c8`. For all 26 canonical `.lean` files under `CriticalEmbedding/Correction/`, the local UTF-8 file bytes produced the Git blob SHA-1 listed in the complete pinned tree. The SHA-256 of the sorted manifest of `path<TAB>git-blob-sha<LF>` is `2614f0dbda0badbf8e28cb2bf340b0a042c022af19cdf4d6d3e335c7e29c8b3f`. The referenced blueprint was verified separately.

| File under `CriticalEmbedding/Correction/Phase1/` | Git blob |
|---|---|
| `InterfaceChecks.lean` | `74df34ea56c3af911e74a726a8a879e7b31f7557` |
| `AlgebraChecks.lean` | `8133d106ce8082dc4baf8ecd696983fc1487371c` |
| `OccupationDivisionChecks.lean` | `38b46fa873711af668ae2c8bd6147e3b68e3fa85` |
| `HermiteFiniteCurlInverse.lean` | `a88d1488a00fd179342d809213e5d86b4440c802` |
| `PROOF_BLUEPRINT.md` | `0ad4c6d53de15cfb94b9ff029734b2c0d92e4f27` |
