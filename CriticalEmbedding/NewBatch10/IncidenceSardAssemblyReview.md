# Incidence charts and a common parameter measure

## Status

This is a source-level mathematical handoff for original Reference L10–L12. It adds no Lean theorem and makes no claim to those leaves or their completed assembly. T18 was actually published at `2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6`. The manuscript is pinned to `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Library statements below use Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## One fixed physical matrix parameterization

Let Y be the space of ordered distinct pairs in M, including pairs on different connected components. A preliminary smooth embedding b₀ into E_L gives a nonzero secant z(y) in every pair chart. Put X = E_n × E_n, a = 2n, p = aL, and fix one continuous linear equivalence e : E_p ≃L (E_L →L E_a). It parameterizes the physical matrices for the whole construction.

Define B_y(P) = e(P)(z(y)). Since z(y) is nonzero, evaluation is onto: choose a continuous scalar functional taking z(y) to one and use its rank-one product with any desired output. The existing kernel theorem is applied with S = E_p and target E_a, both carrying their genuine Euclidean inner products. The operator-norm space E_L →L E_a is not silently assigned an inner product.

At a center c, `CriticalEmbedding.Phase1.exists_local_kernel_chart` gives an open neighborhood U_c and a family A_y : W_c →L E_p, where W_c = ker(B_c). The family is smooth on U_c, and actual continuous linear equivalences identify W_c with ker(B_y). Thus B_y ∘ A_y = 0 and range(A_y) = ker(B_y) on U_c. The inverse is the restriction of the fixed center-kernel orthogonal projection.

Set G_c(y,w) = A_y(w). At a marked incidence point, freeze P = A_y(w) and differentiate S_P(y′) = B_y′(P) = e(P)(z(y′)). T18 and the surjectivity of B_y identify surjectivity of DG_c(y,w) with surjectivity of DS_P(y). Differentiating B_y′(A_y′(w)) would instead vary the matrix and lose this material test.

Rank–nullity gives dim(W_c) + a = p, while dim(X) = a. Choose d_c : E_p ≃L X × W_c. This changes source coordinates of the local incidence projection only. The matrix parameterization e and target E_p remain identical for all centers.

## Use the exact equal-dimensional Sard interface

Write H_c = G_c ∘ d_c : E_p → E_p. Let C_c consist of source points t with d_c(t) in U_c × W_c for which the material derivative of the fixed matrix's secant is not onto. By T18 and the chain rule, DH_c(t) is not onto on C_c, so det(DH_c(t)) = 0.

Mathlib's `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` accepts a specified derivative family f′ and the two hypotheses:

- For every t in C_c, `HasFDerivWithinAt H_c (f′ t) C_c t`.
- For every t in C_c, `(f′ t).det = 0`.

The ambient space is a finite-dimensional real normed space with its compatible Borel measurable structure; μ is an additive Haar measure, as required by the surrounding declaration context. These instances are provided by the stated Euclidean or finite-function models and their volume measures.

Choose f′(t) = DH_c(t). Because the chart domain is open and contains d_c(t), smoothness there first supplies the ordinary derivative. Restrict that certificate to C_c. The theorem requires neither measurability of C_c nor uniqueness of derivatives within C_c. It gives zero outer measure of H_c(C_c) for the same fixed additive Haar measure on the parameter space.

## A countable collection of genuine chart images

A compact manifold with a second-countable Euclidean model is second countable by `ChartedSpace.secondCountable_of_sigmaCompact`. Products and subspaces inherit second countability, so Y is second countable. The Hausdorff condition makes the complement of the diagonal open when an open pair-chart description is needed.

Pull each U_c back to an open neighborhood O_c of c in Y. The exact declaration name is `TopologicalSpace.isOpen_iUnion_countable`; `SecondCountableTopology Y` is its hypothesis, not part of its name. It selects countably many O_c with the same union, without requiring the index type to be nonempty.

For a bad matrix choose an actual bad ordered pair, then a selected O_c containing that pair. The inverse kernel chart supplies w. The matrix therefore belongs to H_c(C_c). The global exceptional set is contained in a countable union of these critical images; `measure_biUnion_null_iff` and `measure_mono_null` then give zero measure. No uncountable union of null sets is used. If Y is empty, this exceptional set is empty. Cross-component ordered pairs are included, and the eventual good parameter works for every component simultaneously.

## Align the published strict-dimension interface

`Reference.ae_linear_projection_avoids_family` uses volume on Π_p = (Fin p → ℝ), with output Π_a. These types are not definitionally the Hilbert models E_p and E_a. Their measures must not be combined by pretending their types or normalizations agree.

Fix q_p : Π_p ≃L E_p and q_a : Π_a ≃L E_a. For each chart use

H_c^Π = q_p.symm ∘ G_c ∘ d_c ∘ q_p : Π_p → Π_p.

Apply the equal-dimensional Sard theorem directly on Π_p. For the strict-dimension tangent-family interface, use the same physical matrix with output coordinates changed:

t ↦ q_a.symm ∘ e(q_p(t)).

Postcomposition supplies a continuous linear equivalence of matrix spaces. The two exceptional sets now use the same parameter type and the same volume by construction. The actual selected matrix remains e(q_p(t)). Kernel charts are still constructed on the Hilbert model E_p.

The original L07 normalized-tangent route has material dimension 2n−1 < 2n; constructing its normalized chart families remains that owner's obligation. The published avoidance helper supplies the strict-dimension interface. A separate local check is that the unnormalized tangent incidence, with v ≠ 0, has a nonzero radial direction (0,v) in the material derivative's kernel whenever the matrix kills the tangent vector. This suggests another equal-dimensional critical-image argument, but is only a mathematical observation here. No replacement of the owner's route or new claim is made.

## Immutable sources

- [Local kernel charts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Foundations/Phase1/KernelBundle.lean), blob `089fca0832145085e4617dcdebb9692f289c364a`, lines 62–69 and 110–116.
- [T18's actual surjectivity consumer](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/NewBatch10/OperatorEvaluationRangeChecks.lean).
- [Equal-dimensional Sard](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/Jacobian.lean), blob `31b6014f2af1bf819e84799e91261cccbc9ef01c`, lines 643–647.
- [Second countability](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ChartedSpace.lean), blob `7bfc282a369faf220cc2ee614640eb698d59a4d9`, lines 236–240.
- [Countable subcollection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Bases.lean), blob `6248ed0db273996cacee25edc9fc9734dccbc7ec`, lines 928–941.
- [Null unions and monotonicity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/OuterMeasure/Basic.lean), lines 52 and 105–123.
- [Existing projection avoidance](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2ac0adfa5cacf5ddb7afa59cb4e3079c0febbac6/CriticalEmbedding/Reference/HeightExistence.lean), blob `ef5f794c157b91e98190574eacbd6f6c70e4060a`, lines 27–68.

The remaining formal work is the actual Reference chart construction, dimension identifications, critical-set containment, countable cover and common-parameter election. The unconditional Theorem 1 remains open.
