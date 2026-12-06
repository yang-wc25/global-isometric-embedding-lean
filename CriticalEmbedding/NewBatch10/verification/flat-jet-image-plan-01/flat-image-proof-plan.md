# Flat critical images in finite-dimensional parameter space

This source audit uses the single proposed declaration in `flat-image-contract-proposal.md` (10,364 bytes, Git `f396a309238f6a62e888c1593d463d3f387ee9f6`). Let `d` be the real dimension of the source and let `q=k+1`. The quantitative statement used in the proof is `dimH (f '' s) ≤ d / q`. The proposed public conclusion is the vanishing of Lebesgue outer measure on the actual target `Fin m → ℝ`. The argument below covers arbitrary subsets, including nonmeasurable ones. This is a proof plan with zero native checks.

```lean
import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Topology.MetricSpace.HausdorffDimension

open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

theorem volume_image_eq_zero_of_iteratedFDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m k : ℕ} {s : Set E} {f : E → (Fin m → ℝ)}
    (hf : ∀ x ∈ s, ContDiffAt ℝ (k + 1) f x)
    (hflat : ∀ x ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0)
    (hdim : Module.finrank ℝ E < (k + 1) * m) :
    MeasureTheory.volume (f '' s) = 0
```

The two proposed ordinary imports are `GlobalEmbedding.Offline.TaylorAlongLine` and `Mathlib.Topology.MetricSpace.HausdorffDimension`. The underlying sources in this audit are globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All file references below are relative to those two dependencies.

## 1. Extract a single regularity and derivative bound around each center

Fix `x∈s`. The order `q` is a **finite natural number** in `iteratedFDeriv ℝ q f`. Smoothness in `ContDiffAt` uses its canonical image in `ℕ∞ω`. The notation `∞` here is the inner top `((⊤ : ℕ∞) : WithTop ℕ∞)`, and the outer top is analytic order `ω`. The finite order occurring in `hf x hx` differs from the inner top. For normalization of casts, use the natural sum `q=k+1` first, then use natural cast addition, `WithTop.coe_natCast`, injection of the outer coercion, and `ENat.natCast_ne_top` on the inner natural cast. The same finite-successor spelling already occurs in the pinned Taylor declaration. No localization assertion at order ∞ is required. [FTaylorSeries:109–121, ContDiff/Defs:1035, Data/ENat/Basic:192]

* `ContDiffAt.eventually` applied to `hf x hx` and the finite-order inequality gives `∀ᶠ y in 𝓝 x, ContDiffAt ℝ q f y`. This supplies differentiability on the full segment used below, including points outside `s`.
* `ContDiffAt.continuousAt_iteratedFDeriv` with the same order on both sides gives continuity of the actual `q`-th iterated derivative at `x`. Norm continuity now gives the eventual bound `‖iteratedFDeriv ℝ q f y‖ < B` for `B = ‖iteratedFDeriv ℝ q f x‖ + 1`. The chosen `B` is positive.
* Intersect the two ambient neighborhoods, then apply `Metric.mem_nhds_iff` to obtain `ε>0` with `Metric.ball x ε` contained in that intersection. Set `t = s ∩ Metric.ball x ε`. `inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hε)` gives `t ∈ 𝓝[s] x`. Each center has its own `B` and `ε`. The dimension theorem explicitly permits that dependence.

This avoids compactness of a closed ball and a global bound on a higher derivative. The chosen source instances give second countability via `FiniteDimensional.proper_real` and `secondCountable_of_proper`. The finite product of complete real lines supplies the Taylor theorem's target completeness. [ContDiff/Comp:830, MetricSpace/Pseudo/Defs:777, Topology/NhdsWithin:156, Normed/Module/FiniteDimension:554, MetricSpace/ProperSpace:67]

## 2. A two-point Taylor bound on that same set

Fix independently `y,z∈t`. Take Taylor center `y`, increment `v=z-y`, and order `k`. Every point `y+u•v`, `u ∈ [0,1]`, is in the chosen ambient ball by `convex_ball x ε` and `Convex.add_smul_sub_mem`. Both the regularity and the bound `B` from step 1 therefore hold at each such point. The flatness of derivatives is needed only at `y`, which belongs to `s`. The segment itself may leave `s`. [Analysis/Normed/Module/Convex:62, Analysis/Convex/Basic:491]

Expand `GlobalEmbedding.Offline.frechetTaylor f k y v` over `Finset.range (k+1)`. The index 0 belongs to this range, even when `k=0`. Its contribution is `f y`, by `iteratedFDeriv_zero_apply`, `0! = 1`, and unit scalar multiplication. For each other index `j`, its membership and `j≠0` give precisely `1≤j≤k`. Apply `hflat y hy j` to the whole multilinear map, evaluate the zero map on the constant vector tuple, and use scalar multiplication by a scalar on zero. Isolating the summand at 0 with `Finset.sum_eq_single` leaves exactly `f y`. In particular a nonzero constant value survives this reduction. [Offline/TaylorAlongLine:32, ContDiff/FTaylorSeries:815]

`GlobalEmbedding.Offline.norm_sub_frechetTaylor_le_of_contDiffAt` uses `q=k+1` on the segment and divides its bound by `k!`. With `y + v = z` it gives

\[
  \|f(z)-f(y)\| \leq \frac{B}{k!}\,\|z-y\|^{k+1}.
\]

The constant `B/k!` works for **all** pairs `y,z∈t`. Reading only the estimate with `y=x` would leave the two-point hypothesis of `HolderOnWith` unproved. [Offline/TaylorAlongLine:102–108]

## 3. Convert the estimate to the actual Hölder and null-set interfaces

1. Set `C : ℝ≥0` with value `B / k!` and `r = (q : ℝ≥0)`. The pinned `HolderOnWith C r f t` uses extended distances with right-hand side `(C : ℝ≥0∞) * edist y z ^ (r : ℝ)`. Apply the real inequality of step 2 to the reversed pair if necessary to match the exact order in `dist_eq_norm`. Apply `ENNReal.ofReal_le_ofReal` and use `edist_dist`, `ENNReal.ofReal_mul` for the nonnegative coefficient, `ENNReal.ofReal_pow` for the nonnegative distance, and `ENNReal.ofReal_coe_nnreal` for `C`. Normalize `NNReal.coe_natCast` and `ENNReal.rpow_natCast` to match the natural power with the expected real exponent. This uses only `r>0`. Exponents greater than one are allowed on the subset `t`. [MetricSpace/Holder:57, Pseudo/Defs:207, Basic/ENNReal/Real:297–306, SpecialFunctions/Pow/NNReal:687]
2. `dimH_image_le_of_locally_holder_on` takes exactly the sets `t ∈ 𝓝[s] x` and the center-dependent nonnegative constants above. It gives `dimH (f '' s) ≤ dimH s / (r : ℝ≥0∞)`. Its proof selects the countable neighborhood cover. Monotonicity of `dimH` under inclusion in `univ` and `Real.dimH_univ_eq_finrank E` give `dimH s ≤ (Module.finrank ℝ E : ℝ≥0∞)`. [Topology/MetricSpace/HausdorffDimension:315–325,493]
3. Write `d = Module.finrank ℝ E`. For `ENNReal.div_lt_iff` take the denominator `(r : ℝ≥0∞)`, which is nonzero and finite. The two disjunctive side conditions are discharged on the denominator side. The required comparison `d<mq` follows from `hdim` by commutativity and casting the natural inequality to `ℝ≥0∞`. `ENNReal.coe_natCast` identifies the two ways of casting `q` or `m`. Equivalently apply the division test directly to `dimH s` using `dimH s ≤ d < m*q`. Thus `dimH (f '' s) < ((m : ℝ≥0) : ℝ≥0∞)`. [Basic/ENNReal/Inv:422, Basic/ENNReal/Basic:509]
4. `hausdorffMeasure_of_dimH_lt` with `d := (m : ℝ≥0)` gives zero Hausdorff measure at the real exponent `((m : ℝ≥0) : ℝ)`. `MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m)` gives equality to the canonical Lebesgue measure on the finite **sup-norm** function space. Rewrite `Fintype.card_fin` and `NNReal.coe_natCast` to match the same exponent. No factor from a change of norm or unnormalized Haar measure enters. Both the local-cover theorem and the final zero evaluation apply to arbitrary sets. [HausdorffDimension:131, MeasureTheory/Measure/Hausdorff:889]

## Material cases and limits

* If `d=m+1` and `m≥2`, use `k=1` on the rank-zero locus. The required strict inequality is `m+1<2m`. `iteratedFDeriv_one_apply` converts the caller's zero first derivative to multilinear-map vanishing by extensionality. If `d=2,m=1` the quadratic bound gives only dimension at most one. On the twice-flat subset, `k=2` gives `2<3`. The identity `iteratedFDeriv_two_apply` identifies the two-argument map with the derivative of the actual `fderiv` applied in order. The twice-flat application uses finite order three near each point. The complementary rank-zero stratum with nonzero Hessian, the positive-rank chart induction, Fubini, and the endpoint-collar construction remain separate inputs. [ContDiff/FTaylorSeries:939–951]
* In the two proposed anonymous checks, the first map has domain `Fin 3 → ℝ` and target `Fin 2 → ℝ`, on its actual zero-first-derivative locus. The second has domain `Fin 2 → ℝ` and target `Fin 1 → ℝ`, on its actual first-and-second-derivative zero locus. Thus the dimension comparisons reduce to `3 < 4` and `2 < 3`. Both use the original coordinate map on the full stated subset.
* When `k=0`, there is no positive flatness condition. The argument specializes to the locally Lipschitz image of a source of strictly smaller dimension. When `m=0`, the stated dimension hypothesis is impossible. When `d=0<m`, all estimates still apply. Empty, nonclosed, and nonmeasurable source sets require no changes.
* Strictness matters to this contract. With `k=0`, `f` the identity on the whole real line, and `d=m=1`, equality in the dimension comparison permits a positive-measure image. In the scalar excess-one endpoint the strict estimate gives no conclusion for the full C² rank-zero set at `k=1`. A sharper endpoint argument would have to control Hausdorff measure itself. The feasibility finding here concerns only the stated flat-image implication.

The material-specific steps of the original relative transversality argument remain with the existing owner. No new declaration, claim, or compiled result is recorded by this plan.

## Import mode of the proposed producer

For the two imports in this plan, the coordinator selected the ordinary file header shown above. The candidate path is `CriticalEmbedding/NewBatch10/FlatJetImage.lean`. Its proposed prefix through the conclusion and one LF is 593 bytes, Git `5cc06d5c6b5049c9bfd5a240ab013dc23caebcb7`, SHA-256 `821ddc1ca5ec1169e09bd97bc4d7c9ebb268c113a0988563576caa756a74a7d7`. The declaration itself has 427 bytes before that LF, Git `bdae2c1098e1ad623c59b5bb3b735a6c33db6526`. The namespace-closing `end` belongs after the eventual proof. This review contains the prefix alone.

* The pinned `GlobalEmbedding/Offline/TaylorAlongLine.lean` begins with four ordinary imports and has no `module` header (lines 1–4, Git `a13419280b739291081d41fdb9da871755be3496`). A regular `module` file can only import dependencies that themselves participate in Lean's module system.
* In Lean 4.35.0, `src/lean/Lean/Elab/Import.lean:150–159` sets the command-line import level to `.exported` for a `module` file and to `.private` for an ordinary file, then passes that level to `importModules`. In `src/lean/Lean/Environment.lean:2116–2120`, an import level below `.private` causes the loader to inspect **each direct import**. For a dependency with `isModule = false` it throws the diagnostic “cannot import non-`module` {i.module} from `module`”. The check also covers `public import`. This happens during header processing, before any declaration or proof is elaborated. The exact compiler sources read were `/workspace/scratch/b1a940cedd9f/toolchain/lean-4.35.0-linux/src/lean/Lean/Elab/Import.lean` (Git `1335a89776762c65c6df53f3028fbae9cba85513`) and its sibling `../Environment.lean` (Git `ee36b8e4fc921db8f1b3e4cfb5045f49fb008c07`).
* The ordinary consumer of a modern Mathlib module may receive a separate Lake advisory from `src/lean/lake/Lake/Build/Module.lean:408–425`. The existing T26 `EqualDimRegularZeros.lean:1–3` demonstrates the applicable shape with an ordinary producer importing two legacy GlobalEmbedding sources and a Mathlib source. T28's dependencies are all modern Mathlib modules, so its public imports cannot establish compatibility for the pinned Taylor module. The T29 conclusion above is based on the compiler's source, with no T29 compilation or registration performed in this review.

The earlier 9,703-byte independent review is preserved verbatim in `proof-plan-before-module-review.md`.
