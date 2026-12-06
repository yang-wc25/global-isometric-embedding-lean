# T8-C: exact equivalence between condition (A) and the shifted curl floor

Frozen interface plan. The owned public file is `CriticalEmbedding/ThirdBatch08/ShiftedCurlEquivalence.lean`. The independent consumer file is `CriticalEmbedding/ThirdBatch08/ShiftedCurlEquivalenceChecks.lean`. The checked main is `4b104ddf41c74d879a4e4ae2419ff7d039dcfd2f`, full 12,668-entry tree `95628a14cd6d9f83109fa1c5104056976db274e4`. The ledger covers 674 distinct Issue 1 comments through `7461527620`. Registered as [Issue 1 comment 7461599088](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461599088), fully read back. At this phase there is no C Lean implementation or native validation.

## Frozen single declaration

```lean
import CriticalEmbedding.Correction.Phase1.InterfaceChecks
import CriticalEmbedding.Correction.Phase1.AlgebraChecks

open CriticalEmbedding.Correction.Phase1

namespace CriticalEmbedding.ThirdBatch08

theorem diophantineRatio_iff_le_and_shiftedCurlFloor
    {ε lambdaPlus lambdaMinus : ℝ}
    (hp : 0 ≤ lambdaPlus) (hm : lambdaMinus < 0) :
    DiophantineRatio ε (lambdaPlus / |lambdaMinus|) ↔
      ε ≤ lambdaPlus / |lambdaMinus| ∧
        ShiftedCurlFloor ε lambdaPlus lambdaMinus
```

The display fixes the public type. The tolerance ranges over all real numbers. Both predicates are the original definitions. This small integration module imports their existing source, including its transitive dependencies. The earlier volume producer can continue to use its narrow imports. The definition of `DiophantineRatio` quantifies over all integer numerators. The shifted occupations in `ShiftedCurlFloor` test exactly the positive integer numerators and positive natural denominators.

## Proof dependencies

1. Put `d = |lambdaMinus|` and `r = lambdaPlus / d`. From `hm` obtain `0 < d`, `lambdaMinus = -d`, and `d*r = lambdaPlus`. From `hp` obtain `0 ≤ r`. Evaluating (A) at `j = 1`, `i = 0` gives `ε ≤ r` for every real `ε`.
2. For the forward implication with `0 < ε`, use the first component of the original `shiftedCurlFloor_of_diophantine` at `r` with ratio identity `rfl`. For `ε ≤ 0` each proposed lower bound for `ShiftedCurlFloor` is nonpositive since `d > 0` and `((p:ℝ)+1)^2 > 0`. The absolute value on the right is nonnegative. This also covers `ε = 0`, without claiming positivity of the denominator at zero tolerance.
3. For the reverse implication let `j : ℕ` be positive. For `0 < i : ℤ`, write `j = p+1` and `i = ((q:ℕ):ℤ)+1`, using positivity of **both** indices. For these same `p,q`, the absolute shifted expression is `d * |(j:ℝ)*r - (i:ℝ)|`. Cancel `d > 0` from the supplied floor. This recovers exactly the condition (A) inequality for positive `i` and every `ε`.
4. For `i ≤ 0`, use `0 ≤ r`, `1 ≤ (j:ℝ)` and `ε ≤ r`. Then `ε/j² ≤ r/j² ≤ r ≤ j*r ≤ j*r-i = |j*r-i|`. This argument covers negative tolerances as written. Together with step 1 it proves that the entire nonpositive-numerator branch is equivalent to its single test at `j=1`, `i=0`.

## Checks and physical use

- At `lambdaPlus=0`, `lambdaMinus=-1`, `ε=1/2`, every shifted inequality holds since its left side is at most `1/2` and its right side is `q+1 ≥ 1`. Condition (A) fails at `j=1`, `i=0`. This independently detects deletion of the scalar guard under the submitted nonnegative-branch hypothesis.
- At `ε=0`, both predicates hold, including when a shifted divisor vanishes. For example `lambdaPlus=1, lambdaMinus=-1, p=q=0` gives an actual zero divisor. Any positivity conclusion here would be wrong. At `ε<0`, checking a nonresonant and a resonant spectrum gives the same truth values for both predicates and the guard.
- On a fixed material slice in the existing B06 window, keep its literal `H`, `U`, `Z = sqrtWeightedColumns (phaseImaginaryWeight H) U`, and `p`. At each `s` use `lambdaPlus = spectralPlus (gramCross Z) (gramDet Z)`, `lambdaMinus = spectralMinus (gramCross Z) (gramDet Z)` evaluated at `(p,s)`. The actual `spectralRatio` is definitionally their displayed quotient. H31 supplies signs, spectral membership for the same `twoColumnOperator Z`, and uniform `c < lambdaPlus < C`, `c < |lambdaMinus| < C`, with `0<c<C`. It follows that `c/C < r < C/c`. For the physical small-tolerance range `ε ≤ c/C`, the scalar guard holds throughout this same window. Consequently the physical failure of `ShiftedCurlFloor` and the full failure of condition (A) agree there, and hence agree almost everywhere under any *specified* law supported there. For any real `ε` without a size restriction, the exact failure set on the window is `{r<ε} ∪ {¬ ShiftedCurlFloor ε lambdaPlus lambdaMinus}`.
- A future single-site probability application still needs its actual draw, support, slicing/density and range. For `0 ≤ ε ≤ 1`, T8-A/B estimate the full arithmetic failure under their own hypotheses. The preceding equality identifies that event with failure of the physical floor when the physical guard holds. The present public type contains no probabilistic or smooth-selection claim and makes no assertion about the original mixed-label selection.

## Source identity and ownership

At intake `d168aac74c00c613596481203a011b8d9bff09c8`, the local source bytes matched the full pinned Git tree for the inputs below. At the checked main, the coordinator fetched the full contents of the two mandatory correction imports again and matched both Git blobs and both local file hashes. The fixed material producer's actual-window statements are on lines 72–99. The shifted-divisor statement at lines 100–108 is for its selected time `τ p`.

| Source | Declaration | Git blob |
|---|---|---|
| `CriticalEmbedding/Correction/Phase1/InterfaceChecks.lean` L67, L73 | `DiophantineRatio`, `ShiftedCurlFloor` | `74df34ea56c3af911e74a726a8a879e7b31f7557` |
| `CriticalEmbedding/Correction/Phase1/AlgebraChecks.lean` L27 | `shiftedCurlFloor_of_diophantine`, positive tolerance, forward floor and nonzero denominators | `8133d106ce8082dc4baf8ecd696983fc1487371c` |
| `CriticalEmbedding/NewBatch06/QuadraticDiophantine.lean` L17, L54 | quadratic-surds condition (A), uniform lower bound at a fixed surd | `b2bf855823bc4ebbbc11b6f95f507e62faa47378` |
| `CriticalEmbedding/NewBatch06/PhysicalRootDivisors.lean` L17 | same physical operator at the smooth hitting time | `31ba501d3b7f47f601b3cc26c7ee5cb523daba9d` |
| `CriticalEmbedding/NewBatch06/FixedMaterialDivisorReserve.lean` L16 | `exists_fixedMaterial_physical_shifted_divisor_reserve` | `8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9` |

The 674 distinct comment bodies were checked for both predicate names, the two directions, signed versus nonpositive integer numerators, the shifted divisor and B06's physical-window scopes. The original #8 comments `7416619244` and `7416806569` use the forward bound. B06 `7443932780` supplies uniform spectral margins, `7444457374` supplies a floor at a fixed quadratic surd, `7444586769` applies it at the chosen time, and `7445425726` constructs the material window. TB10.N01 `7460598164` and its validation `7461142721` cover scalar submersion slicing. T8-A `7460520651` and T8-B `7461030493` cover arithmetic bad-set volume and an actual dominated source law. None states the guarded converse. Comments 668–674 were also read in full. Their substantive new interfaces concern a moving register chart, cubic tensor data, Gram pivot zero sets and a buffered coefficient dictionary. TB10.N01 itself is present at the checked main. Its 4,485 bytes match Git blob `3cd89cfff3484a29c8370215d146bf67856eca7f` in `Validation/B/UPSTREAM_PUBLICATION.json`. The same comparison covered the 26 original Correction Lean files and 68 NewBatch06 Lean files in the published-source mirror. The candidate only concerns the two scalar predicates and imports no B06 material-geometry producer.

## Integration gate

This is a complementary leaf beneath the existing Correction/Q02.03 graph. The fixed upstream mathematical source remains the TeX at 60a95780c6dbbfca98a43b67b6837965cf17ff1d. The two imports, their names and the public header above are frozen; no additional public predicate, source-law assumption or main-theorem premise is introduced. Because InterfaceChecks is a legacy module and AlgebraChecks is a module-format file, the consumer must use ordinary legacy imports of both actual sources. No foreign source is reformatted. Root will start implementation only after this plan and the independent review are on main and fully read back. Acceptance requires the exact source compiled, independent consumers, actual #print axioms, explicit Lake targets and the existing default entry, with all failures and warnings retained. The default entry defines the target proposition and is not itself a proof of Theorem 1. Shared definitions, pins and root imports are untouched; other owners retain the actual spectral geometry, sampling, inverses and global theorem.

