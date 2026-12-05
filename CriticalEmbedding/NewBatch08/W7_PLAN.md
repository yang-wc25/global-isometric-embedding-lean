# Finite guarded intensities at fixed sampling sites

TeX 2982–2985 assigns a common intensity to the angular strata of a
window at a fixed site. TeX 3049–3075 specifies its broad guard, baseline
and finite signed correction. W7 uses their attained values at the
selected centers in the real self-pair diagonal already treated by W6d2.

## Intensity bounds

The reuse agent owns `FiniteGuardedIntensityBounds.lean`. Its sole public
theorem is `CriticalEmbedding.NewBatch08.finite_guarded_intensity_mem_Icc`.
Its ordered arguments and conclusion are frozen below.

```lean
{X ι : Type*} [TopologicalSpace X]
(I : Finset ι) (degree : ι → ℕ) (ζ Q e0 : X → ℝ) (r : ι → X → ℝ)
(C : ι → ℝ) {S : Set X} {d ell m Z Aq B0 : ℝ}
(hell : 0 < ell) (hd : 0 ≤ d) (hsmall : d / ell ≤ 1)
(hm : 0 < m) (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
(hdegree : ∀ a ∈ I, 1 ≤ degree a)
(hplateau0 : ∀ x ∈ S, e0 x ≠ 0 → ζ x = 1)
(hplateauR : ∀ a ∈ I, ∀ x ∈ S, r a x ≠ 0 → ζ x = 1)
(hbase : ∀ x ∈ S ∩ tsupport ζ, m ≤ Q x + e0 x)
(hprice : ∀ a ∈ I, ∀ x ∈ S ∩ tsupport ζ, ell^degree a * |r a x| ≤ C a)
(hbudget : (d/ell) * ∑ a ∈ I, C a ≤ m/2)
(hζ : ∀ x ∈ S ∩ tsupport ζ, |ζ x| ≤ Z)
(hQ : ∀ x ∈ S ∩ tsupport ζ, |Q x| ≤ Aq)
(h0 : ∀ x ∈ S ∩ tsupport ζ, |e0 x| ≤ B0) :
∀ x ∈ S, guardedIntensity ζ Q (finiteInnerCorrection I degree d e0 r) x ∈
  Set.Icc 0 (Z^2*Aq + B0 + m/2)
```

W5's `finite_guarded_sqrt_recoverOn` identifies the actual intensity
as a square and yields its lower bound. On the closed guard support,
`finite_positive_degree_tail_abs_le` and the margin budget bound the full
signed tail in absolute value by m/2. The remaining two terms satisfy
`ζ(x)^2*Q(x) ≤ Z^2*Aq` and `e0(x) ≤ B0`. At the other points of S,
`finiteInnerCorrection_plateau`, `guardedIntensity_eqOn_plateau` and
the vanishing guard give the exact intensity zero. The inputs on the
closed support suffice even for a nonempty S outside that support.

## Finite sampled diagonal

The root owns `FiniteGuardedSampledDiagonal.lean`. Its endpoint
`finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts` imports
the intensity theorem and
`sampled_metric_diagonal_jet_le_of_bucket_counts`. On a real normed
model space E, each b in the finite chart/window/site bucket set J has
its own `S b : Set E`, `ζ b Q b e0 b : E → ℝ` and
`r b : ι → E → ℝ`. All buckets share the finite correction menu I,
degree and C, a positive packet width d equal to the correction width,
the slow scale ell, reserve m and ceilings Z,Aq,B0. The plateau, baseline,
tail coefficient and all three absolute value hypotheses in the first
theorem apply separately for every b in J on its own S b or the relevant
intersection `S b ∩ tsupport (ζ b)`. The ratio budget uses the common
menu and scales. The W6d2 centers are already in the same observation
space E, and the true profiles have a common real inner-product target.
Transport from charts into E belongs to their construction.

The separate finite packet label set is L. Its map takes every selected
label to J. Membership of a selected center means
`∀ i ∈ L, p (bucket i) ∈ S (bucket i)`. The theorem places no such
membership requirement on a bucket with no selected label. It permits
different windows at the same physical center to carry different
intensities. Choosing constant families of fields and pricing sets
recovers the single-window specialization.

The literal sampled argument at label i, with b equal to `bucket i`, is
`guardedIntensity (ζ b) (Q b) (finiteInnerCorrection I degree d (e0 b) (r b)) (p b)`.
The native position is that intensity's sampled coefficient
`sqrt(mass) * sqrt(t_i * angularWeight i)` times the actual
`centeredPosition d (p (bucket i)) (f i)`. The differentiated function
is the sum over L of the individual native self-pairings evaluated on
u,v. With nonnegative angular weights of total at most one in each
bucket, one shell population constant M and profile prices A and B at
orders (K,k+1) and (0,k+1), its d-scaled grade-k bound is

```
(2*M) * 2^k * (Z^2*Aq + B0 + m/2) * (A*B) * (‖u‖*‖v‖).
```

The intensity interval and the endpoint use values of the original inputs.
The W5 shoulder regularity results separately specify hypotheses for a
smooth square root. W7 differentiation takes place in the observation
variable at the fixed centers, and the separately profiled angular terms
retain their actual angular weights. The full paired Gram, angular-node
construction and Hermitian phase projection retain their existing owners.
