# Author handoff for the finite C² scalar critical image

The final private statement concerns one map `f : E → (Fin 1 → ℝ)`, with `E` any real normed space of finrank two. On an arbitrary set `s`, it assumes ambient `ContDiffAt ℝ 2 f x` and `fderiv ℝ f x = 0` at every member. It concludes `volume (f '' s) = 0` for the original target volume. The argument assumes no measurability of the set or its image. All seven declarations are private and use the same source file.

## Seven declarations in dependency order

| Declaration | Inputs consumed and output |
|---|---|
| 1. `small_holder_on_ball` | At each twice-flat center and each positive ε, continuity of the actual second derivative gives a ball on which its norm is less than ε. The degree-one Taylor estimate on the segment between two points of the ball, based at the first point where the derivative vanishes, gives the quadratic Hölder bound on the intersection with the set. |
| 2. `eq_zero_of_arbitrarily_small_factor` | For finite extended nonnegative M, bounds A ≤ εM for every positive ε force A = 0. |
| 3. `compact_small_holder_bound` | For a fixed compact K and ε, a countable local Hölder cover and disjoint measurable pieces of K give the bound ε times the two-dimensional Hausdorff measure of K. Measurability is used for those pieces. The intersections of the pieces with s enter only through outer-measure inequalities. |
| 4. `plane_scalar_twice_flat_endpoint` | Applies 1 and 3 on each compact K, then 2 using finiteness of the two-dimensional Hausdorff measure of K. Closed balls of integer radius exhaust the source. The source Borel structure is introduced locally. |
| 5. `nonflatCurveLocalNull` | Takes a C¹ scalar-line level function h at x, surjectivity of Dh(x), constancy of h on s at h(x), and actual zero derivatives of f on s. Gives an open V containing x with zero target volume for f(s ∩ V). |
| 6. `plane_scalar_nonflat_critical_image` | At each member with nonzero second derivative, constructs the particular h required by 5. Countable local nullity gives zero volume for the image of this arbitrary subset. |
| 7. `plane_scalar_critical_endpoint` | Calls 4 on the subset where the actual second derivative vanishes and 6 on its complement in s. The images are taken under the same f. `Set.image_union` and `MeasureTheory.measure_union_null` finish the proof. |

## The Hessian and the one-dimensional chart

Fix x in the nonflat subset. The witness a for the nonzero bilinear value has two ordered slots. Set v = a(1) and keep it fixed throughout this chart. With h(y) = Df(y)v, the identity is Dh(x)a(0) = D(Df)(x)[a(0)]v. This uses `iteratedFDeriv_two_apply` and `HasFDerivAt.clm_apply` at the constant v. A nonzero derivative is onto the one-dimensional target. Every point of the retained critical subset satisfies h(y) = h(x) = 0.

One complemented-kernel datum φ supplies the coordinate homeomorphism e and the curve g(k) = φ.implicitFunction(h(x), k), written as a curried function in Lean. The kernel K of Dh(x) has finrank one by rank–nullity. Inversion at e(x) gives ambient C¹ for this same g at k₀ = φ.rightFun(x). Finite-order local regularity supplies the neighborhood W of k₀ where g is C¹. With A = g⁻¹(s) ∩ W, the existing filter equality `ImplicitFunctionData.map_implicitFunction_nhdsWithin_preimage` identifies the mapped relative neighborhood with the neighborhood of x within s, since h equals h(x) there. Consequently an open V containing x satisfies V ∩ s ⊆ g(A).

Choose b from the original scalar line onto K by continuous linear equivalence. The map q(t) = f(g(b(t))) is now an endomorphism of the original line. At every t in b⁻¹(A), the chart is differentiable and the outer map f has actual derivative zero, so the chain rule provides the zero derivative for q. Its determinant vanishes in finrank one. The equal-dimensional Jacobian theorem applies on b⁻¹(A) itself, with the original line's volume. No Haar measure transport or measurability of that set is needed.

## Applying the earlier open-domain contract

The 7,894-byte `C2NonflatSardHandoff.md` is Git `abd7df48675112b24ce0771380ccb7fb81eafcd6`. Given its open U, `hf : ContDiffOn ℝ 2 f U`, and `hR` on R, instantiate 6 with s = R. For each x and hx, the exact regularity input is `hf.contDiffAt (hU.mem_nhds (hR x hx).1)`. The remaining arguments are `(hR x hx).2.1` and `(hR x hx).2.2`. For 7 only membership in U and the first-derivative equation are needed. The twice-flat proof uses the small quadratic Taylor constant available at C². Applying T29 with k = 2 would require C³.

## Revision and execution status

Revision 02 supplies the explicit scalar in both uses of `Module.finrank_fin_fun Real`. The pinned source is Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `LinearAlgebra/Dimension/Constructions.lean` lines 318–326. The two edits preserve all declaration heads. The combined source is 17,136 bytes, Git `6a7c79a540c7e3468ebcfbdf02f818d9deea3288`. The same-file audit `ScalarCriticalAudit.lean` is 18,189 bytes, Git `6f64635ef1ab1af872d602907bb81fa4fee06187`. It preserves all seven proofs, replaces four early queries with seven full-signature queries and seven individual axiom queries, and can be mechanically reversed.

This is a private source handoff within the existing finite C² audit. The full positive-rank Sard assembly and the original geometric applications retain their existing owners. Neither candidate has run through Lean. Signature outputs, axiom outputs, newly accepted declarations, and new public names are all zero.
