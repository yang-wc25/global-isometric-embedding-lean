# Independent phase-one review of the real radial Gaussian

## Sole proposed public declaration

The name belongs to namespace `CriticalEmbedding.ThirdBatch08`.

```lean
theorem exists_schwartz_gaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ G : SchwartzMap E ℝ, ∀ x : E, G x = Real.exp (-(‖x‖ ^ 2) / 2)
```

This existential quantifies one real-valued, bundled Schwartz map for all inputs. The factor 1/2 in the exponent and the amplitude 1 at zero are fixed. All intermediate polynomial estimates and any later consumer belong in private or anonymous declarations.

## Scope review through Issue 1 entry 723

I read the full bodies of entries 702–718 from the supplied pages 7–8 snapshot, SHA-256 `81a9ec28d94620166270669107eae3d23ff9bbb7802bdc7a8b86ef418fa7f608`. Its entries follow 701, comment 7461903699, and end with 718, comment 7462145251. I also read the five full subsequent bodies, 719–723, ending with comment 7462258481, in the snapshot with SHA-256 `c4b743f3b9dafe42a947f741b03d9e4be9231d2484e41eace784dc7cc925406a`. I found no claim to this public declaration or to a producer with the same input and conclusion.

| Entries | Reviewed scope |
| --- | --- |
| 702, 711, 717 | TB10's N02 carrier products, label cancellation, gradient movement and an anonymous original-leaf product consumer. The last explicitly retains the physical chirp and envelope with original #8. |
| 703–705, 707 | Existing B01/B10/TB05 queues, active dependency builds and cache-closure corrections. |
| 706, 712 | TB02's normal orthonormal pair on a prescribed ball for an actual immersion. |
| 708, 714 | TB09's uniform shape-synthesis lower bound for one smoothed comparison pair. |
| 709 | TB06's anonymous physical cubic consumers. |
| 710, 716 | TB01's nonzero projective stress axis, real smoothness and module compatibility. |
| 713 | TB04's actual quotient and common differential lift for a matrix pair at a pivot. |
| 715 | TB08's A/B/C renewal and actual sampling-interface boundary. |
| 718 | TB07's quantifiers and constants in a strong mutual Gram estimate. |
| 719, 720, 723 | TB10 carrier-tree consumer plan, TB05 material-kernel/embedding/target reuse, and TB01 moving-register handoff. |
| 721 | End of TB02's first dictionary build and availability of its pinned caches. |
| 722 | TB07's masked four-mode primitive slow velocity. It differentiates an existing finite harmonic primitive and applies physical jet budgets. |

I rechecked the relevant earlier ownership records. Original #8 comments 7415721549 and 7424610664 retain the weighted Hermite realization, complete physical Schwartz identification and two-row inverse. B01 comment 7452770607 supplies a mathematical handoff to that owner; B08 comment 7440952697 takes supplied Schwartz packets, and B10 comment 7461121340 reserves the actual matrix/chirp and physical norms for original #8. B04's radial moments and the export's normalized Gaussian tails concern integration. This proposal supplies an ordinary real radial function with a fixed pointwise formula before those geometric and measure-dependent constructions. In the manuscript fixed at 60a95780c6dbbfca98a43b67b6837965cf17ff1d, lines 2544–2553, 2643–2657 and 2660–2679 additionally use the same complex matrix, whitening, carrier, normalization and an inverse on physical forcing. These operations require further inputs.

## Pinned Mathlib declarations and hypotheses

I compared the following file bytes against `git ls-tree` for `56a005855ea17e0b0958f73ec801ae140b0a1679`. The fixed Mathlib worktree had that same HEAD.

| File under Mathlib | Git blob | Actual use |
| --- | --- | --- |
| Analysis/Distribution/SchwartzSpace/Basic.lean | `1735ccf92ca2bf835aa699a19c5be7bdd7c598ef` | Lines 68–83 define `SchwartzMap` by smoothness and a uniform bound for every pair of natural derivative order and polynomial weight. Lines 900–910 and 965–968 define and evaluate `SchwartzMap.compCLM`. |
| RingTheory/Polynomial/Hermite/Gaussian.lean | `54dc34b2d488645ca05046c303261d9517807238` | `Polynomial.deriv_gaussian_eq_hermite_mul_gaussian`, lines 38–40, identifies each repeated ordinary derivative of the scalar half-square Gaussian with its signed, finite Hermite polynomial times the same Gaussian. |
| Analysis/Calculus/IteratedDeriv/Defs.lean | `c4a6f2057249bc1c4d80cc0a04a130ca73daf4da` | `iteratedDeriv_eq_iterate` and `norm_iteratedFDeriv_eq_norm_iteratedDeriv` identify the one-dimensional Fréchet derivative norm required in the structure. |
| Analysis/Complex/Exponential.lean | `3a772ecf1e240f311ddc2e295106acc12098d08a` | `Real.pow_div_factorial_le_exp`, line 258, holds at every nonnegative real and every natural exponent. |
| Analysis/Distribution/TemperateGrowth.lean | `950b843327d83986651e2d4967a07f2ddea8a8da` | Lines 303 and 324–329 give `Function.hasTemperateGrowth_one_add_norm_sq_rpow` with exactly the normed additive commutative group and real inner-product structure on its domain. |
| Analysis/SpecialFunctions/Pow/Real.lean | `97c12aed7085a7fc77727567d87e508064b49a18` | `Real.sqrt_eq_rpow`, line 990, identifies the square root and real exponent 1/2. |

First apply the elementary exponential bound at |t| to obtain |t|ᴺ ≤ N! exp(|t|). From (|t|−1)² ≥ 0 one has |t|−t²/2 ≤ 1/2. Hence |t|ᴺ exp(−t²/2) ≤ N! exp(1/2) uniformly over every real t. For weight k and a coefficient c at monomial degree j in the nth Hermite polynomial, this bounds its contribution by |c|(k+j)! exp(1/2). Summing finitely many terms gives the required constant. Scalar smoothness and the two iterated-derivative identities then give the one-dimensional bundled witness.

For the general space choose g(x) = √(1+‖x‖²). The rpow theorem at 1/2 gives temperate growth. The exact additional premise of `compCLM` is the existence of k : ℕ and C : ℝ such that ‖x‖ ≤ C(1+‖g(x)‖)ᵏ for every x. Here k = 1 and C = 1 work since ‖x‖ ≤ g(x). Choosing ℝ as both the scalar and the output fulfills the `RCLike` and scalar-action parameters of the section. Pulling back the scalar seed and multiplying by exp(1/2) gives the stated pointwise exponent because g(x)² = 1+‖x‖².

The proof uses no finite-dimensionality, completeness, positive dimension, integral, or measure. On the zero space its unique point has value 1. On an infinite-dimensional or incomplete inner-product space the same polynomial norm bounds work for each derivative order; the proof never invokes compactness of closed balls. No Jacobian, L² normalization, parameter uniformity, Hermite expansion of arbitrary data or physical inverse is supplied by this witness.

An independent consumer can extract the weighted bounds for all iterated Fréchet derivatives of the explicit exponential using equality of functions. On the ray of a unit vector the same witness specializes to exp(−t²/2) for every real t. This document approves the proposed signature and its narrow scope at the stated snapshot. It records no Lean implementation or native result. The coordinator subsequently registered this reviewed signature in [Issue 1 comment 7462299636](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462299636), read its complete body back, and included this review in the phase-one publication. Source-body acceptance remains pending.
