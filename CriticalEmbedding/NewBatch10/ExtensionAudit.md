# Independent audit of the full two-column complement

Line 173 of the manuscript asks for smooth linear coordinates on every fiber of `H = TM ⊕ U`. Line 174 uses their restriction to `TM`. A proof of the former must account for vectors with a nonzero auxiliary component. The starting data at line 165 are a smooth stable trivialization of `H ⊕ ℝ²`. [Manuscript, lines 162–174](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L162-L174)

## Fiberwise inverse

Fix a point, a real vector space `W`, and a linear equivalence `e : W × ℝ² ≃ₗ V` to a real inner product space. Let `a,b` be orthonormal with span the image of `{0} × ℝ²`. Put `K = a⊥ ∩ b⊥` and `Q = twoNormalProjection a b`. Then

$$
L(w)=Qe(w,0), \qquad L^{-1}(k)=\operatorname{pr}_1 e^{-1}(k),\quad k\in K.
$$

Indeed `y − Qy` lies in the distinguished plane, so its inverse image has first coordinate zero. This proves the left inverse. For the right inverse write `e⁻¹(k) = (w,t)`. Then `k = e(w,0) + e(0,t)`. Applying `Q` fixes `k` and kills the second term, proving `L(w)=k`. This argument handles a zero-dimensional complement and requires no dimension bound. It also proves that the specified forward map hits every vector in the common perpendicular even when the original splitting is oblique. [Fiberwise equivalence and inverse formulas](TwoProjectedStableEquiv.lean)

`twoProjectedStableLinearEquiv` only requires the real module structure on `W`. It therefore applies to each `TₓM × Uₓ` with the original fiber operations. For a bounded stable splitting on a normed `W`, `twoProjectedStableEquiv` uses this same algebraic equivalence. Its inverse is continuous by composing the continuous inclusion of `K`, the original continuous inverse, and the first projection. The eighth public declaration, `contMDiff_twoProjectedStableInverse_eval`, concerns a family on one fixed Banach model `W`. Its ambient smooth evaluation formula can be used in local bundle coordinates. Its signature alone supplies no changing target fiber `Uₓ`. [Normed equivalence and fixed-model inverse evaluation](TwoProjectedStableEquiv.lean)

## The same maps after choosing critical coordinates

Let `Sₓ : ℝ^(2n−1) → V` be the synthesis operator from NewBatch02. Its range is `Kₓ`, `Sₓ* Sₓ = id`, and `Sₓ Sₓ*` fixes every element of `Kₓ`. The full fiber coordinate and its inverse consequently satisfy

$$
D_x w=S_x^*Q_xe_x(w,0),\qquad
D_x^{-1}r=\operatorname{pr}_1e_x^{-1}(S_xr).
$$

These identities retain the same original splitting and synthesis in both directions. In particular, `Sₓ Dₓw = Qₓeₓ(w,0)`. The norm of `Dₓw` is the norm of the projected vector. These formulas follow from the fiber equivalences for every `w ∈ Hₓ`. The existing tangent-only theorem gives its conclusion for `w=(v,0)`. [NewBatch02 synthesis and reconstruction](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/39fa74c5c73065ee001b42b4e853d0925110895f/CriticalEmbedding/NewBatch02/TwoColumnCancellation.lean)

Given one full witness `d`, its line-174 tangent injection is `v ↦ (d ⟨x,(v,0)⟩).2` at each `x`. Fiberwise linearity follows from the displayed formula for `Dₓ`. Fiberwise injectivity follows by composing the inclusion of the tangent summand with the linear equivalence `Dₓ`. The smooth total-space inclusion uses the zero section of `U`. Composition with `d` and the second projection gives total-space smoothness for this specific tangent map. This argument relates both manuscript lines using the same choice of synthesis.

## Total-space smoothness

The proposed map `z ↦ (z.proj, D z.proj z.2)` and its inverse over the identity must both be smooth. For the forward direction, insert zero in the two distinguished coordinates while retaining every vector of `Hₓ`. The given full forward evaluation of `e` then applies. Smooth `Qₓ` and `Sₓ*` act on that same evaluation. This proves forward smoothness on the actual total space of `H`. [Total-space proposal](FullBundleTrivializationPlan.md)

The repository's finite-dimensional frame evaluation criterion tests the full forward Hom field at each center on constant model vectors. The center trivialization sends its local section `x ↦ t.symmL ℝ x v` to the constant `v` near that center. The total-space criterion for a section therefore proves the requisite local smoothness. Next `Phase1.contMDiff_bundle_inverse` derives smoothness of the inverse Hom section using a complete source model and the forward Hom section. Evaluating the inverse on `(x,r) ↦ ⟨x,r⟩` gives inverse smoothness on `M × ℝ^(2n−1)`. In packaging the result, retain the forward formula and the equation for the first projection. An unrelated existence claim about a diffeomorphism of the two total spaces would omit the required linear fiber maps. [Frame criterion](../Foundations/Phase1/BundleHomOperations.lean#L33) · [Bundle inverse](../Foundations/Phase1/StressMetric.lean#L198)

The generic implementation `smoothBundleTrivialization` uses those original fiber topologies and employs each center only inside its own pointwise proof. Its two application lemmas specify the actions `z ↦ (z.proj,D z.proj z.2)` and `(x,r) ↦ ⟨x,(D x).symm r⟩`. The manuscript-specific source builds `D` as `cancelledStableLinearEquiv`, proves forward smoothness by `contMDiff_cancelledStableLinearEquiv`, and uses this input to produce a `Diffeomorph` in `exists_critical_stable_bundle_trivialization`. The theorem exposes smoothness and orthonormality of its two witnesses, along with equality to the original distinguished plane. Its coordinate source is `exists_critical_two_column_coordinates`. Its two equations quantify over all of `TM ⊕ U` and all of the trivial target. Those equations exhibit a smooth linear fiber equivalence over the identity. [Generic construction](SmoothBundleTrivialization.lean) · [Full cancellation](StableBundleCancellation.lean)

For each center `x`, converting `D x` to a continuous linear equivalence only requires finite dimensionality of `H x`. In the definition of `LinearEquiv.toContinuousLinearEquiv`, the inverse-continuity proof installs finite dimensionality of the target from that very equivalence. The target `R` therefore needs no separately supplied dimension instance, including on an empty base. [Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L362-L373)

A finite-dimensional model fiber is supplied by the stated rank of the auxiliary bundle in the manuscript. If the application instead accepts an arbitrary normed auxiliary model, finite dimensionality at each center follows algebraically from the full stable equivalence into the finite-dimensional ambient space and the center chart. Pointwise proofs may use that center directly. A global choice of a point would introduce an unnecessary nonemptiness hypothesis. [Full-bundle input](StableBundleRestriction.lean)

## Why restricted smoothness cannot force the full formula

Take the flat 3-torus with its standard tangent frame and `U = T³ × ℝ²`. Choose a point `p`. Let `λ(p)=2` and `λ(x)=1` elsewhere. Each map `eₓ(v,u,s,t)=(v,λ(x)u,s,t)` is an invertible real linear map on the prescribed seven-dimensional stabilized fiber. On the subspace `u=0` its total evaluation is smooth. The two distinguished columns are constant. On a fixed nonzero `u`, the vector `eₓ(0,u,0,0)` lies in the common perpendicular. Every admissible synthesis is isometric on its coordinate space. Hence the length of the prescribed coordinate `Dₓ(0,u)` is `λ(x)‖u‖`, which is discontinuous at `p`. No smooth coordinate realization of this fiber formula can result from restricted smoothness alone. Supplying smooth forward evaluation on the **whole** stable bundle excludes this example. The same example works in every dimension `n ≥ 2` on the flat `n`-torus with auxiliary fiber `ℝ^(n−1)`. The manuscript itself starts with a smooth stable trivialization.

Even a continuous stable bundle isomorphism can fail to realize this prescribed full smooth map under the restricted hypothesis. Take the positive continuous multiplier `λ(x)=1+|sin θ₁(x)|` in a circle coordinate of the torus. The restricted map is unchanged. Along the first coordinate circle the squared norm of `Dₓ(0,u)` is `(1+|sin θ|)²‖u‖²`. At zero its one-sided derivatives are `−2‖u‖²` and `2‖u‖²`. A smooth coordinate map on the full bundle would make this squared norm differentiable.

## Verification

The completed extension check covers 24 distinct public declarations. Twelve tangent and inverse declarations were already published at `7181940ad1f671f73dd4bacb3622b8fb40455a5b`. The generic total-space diffeomorphism contributes three further declarations and the full cancellation contributes nine. `ExtensionChecks.lean` queries those same 24 names. The five T7g compatibility candidates form a separate inventory. The original core receipt covers 46 earlier declarations. [Published tangent subset](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/7181940ad1f671f73dd4bacb3622b8fb40455a5b) · [Declaration and dependency index](verification/extension-declaration-index.json) · [Core receipt](verification/core-2026-12-05/receipt.json)

The independent name comparison used the public declarations of all five implementation and regression modules. Their respective counts are eight in `TwoProjectedStableEquiv`, three in `SmoothBundleTrivialization`, nine in `StableBundleCancellation`, three in `ObliqueTangentCancellation`, and one in `CancellationChecks`. The fully qualified names in the final compiler output agree exactly with that set and with the 24 distinct queries in `ExtensionChecks`. All 24 reports list exactly `propext`, `Classical.choice`, and `Quot.sound`. The final strict check of `StableBundleCancellation`, the strict aggregate axiom check, and the explicit Lake build of `CriticalEmbedding.NewBatch10.ExtensionChecks` and `CriticalEmbedding` all exited with code zero. Lake completed 3222 jobs. [Final receipt](verification/extensions-2026-12-05/round-5/receipt.json) · [Final axiom output](verification/extensions-2026-12-05/round-5/ExtensionChecks-strict.log) · [Lake output](verification/extensions-2026-12-05/round-5/lake-build.log)

All 16 local source files match both their Git blob and their SHA-256 in the final receipt. The final full cancellation source has Git blob `ec3c8019f3ade19241d793fdfec1d9d84ebd3677` and SHA-256 `d88691a29d74ec6dca994826611aaad2f6ee8f0ef872c8c24337967f5abd73c5`. An independent source scan found zero occurrences of the Lean tokens `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, and `implemented_by` in those 16 files. [Source hashes and invocations](verification/extensions-2026-12-05/round-5/receipt.json)

### Failed rounds and the verified prefix

| Round | Outcome |
|---|---|
| 1 | The two-column inverse and `CancellationChecks` each passed its own strict command. The generic diffeomorphism failed on the finite-dimensional fiber instance, whose center argument needed to be explicit. [Receipt](verification/extensions-2026-12-05/round-1/receipt.json) |
| 2 | The corrected generic file passed strictly. The full cancellation failed to elaborate its range witness and local model notation. [Receipt](verification/extensions-2026-12-05/round-2/receipt.json) |
| 3 | The corrected full-cancellation declarations elaborated. The strict command exited with code one because the left-inclusion theorem carried two unused section variables. [Receipt](verification/extensions-2026-12-05/round-3/receipt.json) |
| 4 | The whole-file strict command again exited with code one. The forward-evaluation theorem retained an unused vector-bundle instance after the preceding change. [Receipt](verification/extensions-2026-12-05/round-4/receipt.json) |
| 5 | The full-cancellation strict check, aggregate strict check and Lake build completed successfully. [Receipt](verification/extensions-2026-12-05/round-5/receipt.json) |

The verifier resumed from the successful commands within the earlier failed rounds. The first-round receipt predates its `verified_modules` field, so the second round recovered the first two modules from their actual successful strict command records. Only the generic source changed between rounds 1 and 2. Later rounds reused the corrected generic module; only the full-cancellation source changed between successive rounds 2 through 5. None of the reused modules imports the changed suffix. The separate tangent production check and the earlier dependency build also have successful receipts. [Verifier](verify_extensions.py) · [Tangent production check](verification/extensions-2026-12-05/oblique-cancellation-1.json) · [3213-job dependency build](verification/extensions-2026-12-05/extension-dependencies-1.json)

### Imported sources

The two final build roots reach 33 project-owned Lean modules. Eighteen come from outside NewBatch10, including five NewBatch02 and four Phase1 modules. Nine belong to the published B10 core, three to the published tangent subset and three to the present completion. The independent audit compared the 30 previously published blobs directly with GitHub at the pinned tangent-subset commit. All matched. The remaining three match the final strict receipt. The Lake manifest has SHA-256 `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329`, identical to the core receipt, and selects the same Lean 4.35.0 toolchain. The dependency index lists every module and its direct project imports. [Dependency index](verification/extension-declaration-index.json) · [Published sources used for readback](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/7181940ad1f671f73dd4bacb3622b8fb40455a5b)

The stable splitting `e` and its smoothness are inputs throughout. Producing that splitting for arbitrary closed manifolds and obtaining the exact prescribed metric remain separate obligations for Theorem 1.
