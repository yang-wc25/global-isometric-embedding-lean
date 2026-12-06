# Standard real Gaussian in Schwartz space

The proposed public theorem supplies one real Schwartz map with the prescribed value at every point. The checked project sources, pinned dependencies and 723 distinct comments on Issue 1 contain no earlier producer or claim for this statement. This is a phase-one reuse review. The claim is registered in [Issue 1 comment 7462299636](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462299636); its full body was read back. A Lean proof and its independent verification are pending. [Issue 1 snapshot endpoint](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462258481) · [Project revision at intake](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/4cf05a90b5303225678aab59af1731264893980e)

```lean
namespace CriticalEmbedding.ThirdBatch08

theorem exists_schwartz_gaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ G : SchwartzMap E ℝ, ∀ x : E, G x = Real.exp (-(‖x‖ ^ 2) / 2)
```

The proposed file is `CriticalEmbedding/ThirdBatch08/GaussianVacuum.lean`, with an anonymous consumer in `GaussianVacuumChecks.lean`. The domain can be incomplete or infinite-dimensional. The value at zero is one, including in the zero space. The `SchwartzMap` carries all the weighted Fréchet-derivative bounds for this same function. Its type involves only the real inner-product structure.

## Existing Mathlib results

All Mathlib references use `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Existing declarations | Use in the proposed proof |
|---|---|
| `Real.pow_div_factorial_le_exp`, `Polynomial.induction_on'` | For real `t` and natural `M`, `abs t ^ M * exp (-(t²)/2) ≤ M! * exp (1/2)` follows from `abs t − t²/2 ≤ 1/2`. Polynomial induction applies this estimate to every monomial in an integer Hermite polynomial. [Exponential](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Exponential.lean#L258) · [Polynomial induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Polynomial/Basic.lean#L943) |
| `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian`, `iteratedDeriv_eq_iterate`, `norm_iteratedFDeriv_eq_norm_iteratedDeriv` | The pinned derivative identity uses the exact exponent `-(t²/2)`. The other two declarations convert its one-variable derivatives to the operator norm in `SchwartzMap.decay'`. This supplies the one-dimensional seed. [Hermite identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Polynomial/Hermite/Gaussian.lean#L38) · [Derivative conversions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean#L250) |
| `Function.hasTemperateGrowth_one_add_norm_sq_rpow`, `SchwartzMap.compCLM`, `SchwartzMap.compCLM_apply` | Take `ρ x = √(1+‖x‖²)`. Its temperate growth and `‖x‖ ≤ 1 + ‖ρ x‖` meet the polynomial lower-growth condition of `compCLM` with `k = C = 1`. Multiplication by `exp (1/2)` then corrects the added one in `ρ x ^ 2`. The pullback works in arbitrary `E` because it uses this numerical inequality. [Temperate growth](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Distribution/TemperateGrowth.lean#L327) · [Schwartz composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L909) |

Mathlib also gives one-dimensional weighted Gaussian decay in `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact`. The elementary bound above supplies the required constants with smaller imports. The checked `GlobalEmbedding` collar Gaussian modules at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` supply convolution, analytic approximation and normalized tails. A bundled standard real Gaussian on arbitrary `E` remains a separate input. [Mathlib scalar tail](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean#L66)

## Physical formula and existing ownership

In the manuscript the material data give the same symmetric `H = R + iQ`, `Q > 0`, and `H X_j = f_j`. After whitening, the positive-carrier vacuum is `(m/π)^(n/4) exp(i m R[Y,Y]/2 − m‖Y‖²/2)`. The proposed result supplies its standard real factor at unit scale. Original Correction owns the identification of the physical function at the actual `m` and `H`, the whitening Jacobian, the quadratic chirp, the normalization and the conjugated two-row Schwartz inverse. Its published `occupationDivision_spec` and `occupationDivision_weighted_square_sum` already treat occupation division and its weighted square sum. This candidate adds one public name and introduces no occupation model, Hermite sequence or probability law. [Manuscript, lines 2544–2553](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2544-L2553) · [Whitened vacuum and inverse](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2643-L2679) · [Original Q01 blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4cf05a90b5303225678aab59af1731264893980e/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L46) · [Original #8 ownership](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7424610664)

| Existing batch | Verified interface or handoff |
|---|---|
| B01 | The Gaussian–Hermite–Schwartz handoff describes the physical transfer, Gaussian weight, scaling and Jacobian. It records zero new Lean declarations. [B01 handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7452770607) |
| B04 | `radialGaussianMoment` integrates a radial power against a specific weighted measure. [B04 radial moments](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442799892) |
| B08 | `SchwartzPacketJets` takes a supplied centered Schwartz profile and bounds its packet jets. [B08 packet interface](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440952697) |
| B10 | `hasFDerivAt_mvPolynomial_eval` differentiates a fixed polynomial. The handoff reserves the actual Gaussian, chirp and physical rows for original #8. [B10 polynomial interface](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461121340) |

## Incremental ownership check

The first 701 comment IDs and bodies agree with the previous snapshot. The 22 new bodies, in ledger order from 702 through 723, total 50,048 UTF-8 bytes. Four new public targets concern the normal two-frame, comparison-shape floor, quotient Gram family and masked four-mode slow velocity. The carrier-product claim is an anonymous check. The following groups account for every new entry.

| Entries and comment IDs | Ownership effect |
|---|---|
| 702 `7461938271`, 711 `7462038157`, 717 `7462140899`, 719 `7462226910` | Third #10 renews N02 and hands off integer net labels and derivatives. J6c registers and publishes an anonymous check on signed oscillatory factors `exp(i φₗ / wₗ)`. The full physical chirp stays with original #8. |
| 703 `7461948493`, 705 `7461961076`, 715 `7462089365` | Earlier B01 and B10 report existing work. Third #8 renews A/B/C only. Neither the original #8 nor earlier B04 or B08 registers a new result in this increment. |
| 704 `7461952479`, 707 `7461981683`, 720 `7462228874` | Third #5 reports the queue, corrects a cache count and publishes handoffs on cancellation, embedding and target contracts. |
| 706 `7461975957`, 712 `7462061081`, 721 `7462230710` | Third #2 claims the normal two-frame on a ball and publishes its plan. Its separate DK report describes a failed build and reusable dependency objects. |
| 708 `7461982781`, 714 `7462071274`, 709 `7461998585` | Third #9 claims and publishes a plan for the smoothed comparison-shape floor. Third #6 publishes its anonymous physical cubic-tensor checks plan. |
| 710 `7462012395`, 716 `7462123496`, 723 `7462258481` | Third #1 renews the kernel-axis work, records Gram compatibility and publishes the kernel-axis handoff. |
| 713 `7462067436`, 718 `7462145251`, 722 `7462244318` | Third #4 claims the quotient Gram family. Third #7 refines the cost of a strong Gram term, then claims the slow-velocity budget for masked four-mode primitives. |

The last two intake file SHA-256 values are `81a9ec28d94620166270669107eae3d23ff9bbb7802bdc7a8b86ef418fa7f608` for pages 7–8 through comment 718 and `c4b743f3b9dafe42a947f741b03d9e4be9231d2484e41eace784dc7cc925406a` for comments 719–723. The ownership conclusion applies through comment `7462258481`.
