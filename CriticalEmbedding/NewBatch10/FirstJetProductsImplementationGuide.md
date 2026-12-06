# T19 implementation and geometric reuse guide

## Status and fixed scope

This is a source-reviewed implementation guide for the one pointwise product-jet leaf registered in [Issue 7449289335](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449289335). Its phase-one documents were published at `5ebd18f357e07942814540c1f33176b36b0c1d87`. It changes neither complete header in `FirstJetProductsRemotePlan.md`, neither future source path, nor the two proposed public imports. The producer still has one public name; the observer still has one anonymous example. None of the formulas below is a newly compiled declaration.

All T19 implementation, actual local synchronization and compiler gates await the original executor. Its latest lightweight check finished at 2026-12-06 01:50:33 UTC with HTTP 502 before process creation. The post-publication T18 attempt remains unknown. The 98 published B10 names and historical joint audit of 96 names do not include T19.

The guide has two uses: preparing the frozen FJP0–4 proof, and identifying existing original-owner interfaces for later geometric specialization. The latter does not claim Reference L15/L16, Coefficients/Incidence scalar families, or Stress's global sections.

## 1. Implement the pointwise product-jet span

Fix the material point x. Write

- S = ℝ × (X →L[ℝ] ℝ), the scalar value-and-derivative space;
- Z = F × (X →L[ℝ] F), the vector value-and-derivative space;
- U for the algebraic span of the actual product jets.

The public producer leaves the scalar index ι arbitrary and assumes only `Finite κ` for the vector index. Install `Fintype.ofFinite κ` locally inside its proof. No enumeration instance is added to the public signature.

### FJP1: map all scalar jets into U

For a fixed j, the useful linear map is

\[
\Phi_j(a,\ell)
  =\bigl(a\,t_j(x),\ a\,D t_j(x)+\ell\otimes t_j(x)\bigr).
\]

Here the rank-one map is Lean's `ℓ.smulRight (t j x)`. Use the existing linear projections `LinearMap.fst ℝ ℝ (X →L[ℝ] ℝ)` and `LinearMap.snd`. The first component of Φ is the first projection followed by `LinearMap.smulRight`; the second is the sum of its product with `fderiv ℝ (t j) x` and the covector component. For the latter, fixing the vector in `ContinuousLinearMap.smulRightL ℝ X F` through `flip` gives a continuous linear map in the covector, which can be viewed as a linear map.

First establish a small, explicitly typed evaluation equation for Φ. For a scalar generator, `fderiv_fun_smul (hs i) (ht j)` makes Φ exactly the actual jet of `fun y ↦ s i y • t j y`. The moving term `s i x • fderiv ℝ (t j) x` is essential.

Apply `Submodule.map_span_le` to the scalar generating range and U. Each generator is in U by `Submodule.subset_span`. The joint scalar span hypothesis then puts Φ of every element of S in U. This uses algebraic span; it does not replace an arbitrary scalar jet by one individual generating scalar function.

### FJP2: derive the continuous coefficient lifting

Set
\[
T:(\kappa\to\mathbb R)\to_L F,\qquad T(a)=\sum_j a_j t_j(x).
\]

Start with the linear map `Fintype.linearCombination ℝ (fun j ↦ t j x)`. The exact equivalence `span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ _` converts `hvector` into its surjectivity. The coefficient space is finite dimensional. Install `FiniteDimensional.of_surjective T hT` locally for F, and take `T.toContinuousLinearMap`.

The second argument of `ContinuousLinearMap.exists_rightInverse_of_surjective` is the range equation `T.range = ⊤`. Obtain it using `LinearMap.range_eq_top.mpr`; do not confuse it with an implicit function-surjectivity argument. The result is a continuous linear R satisfying T.comp R = id. Record its pointwise form once:
\[
\sum_j (Rv)_j t_j(x)=v.
\]

This step requires no finite dimensionality or completeness of X. Finite dimensionality of F is a consequence of the inputs. Empty κ forces F to be the zero space by `hvector`, and needs no separate nonempty assumption.

### FJP3: use the same R for values and derivatives

For an arbitrary (v,D) in Z, put
\[
a=Rv,\quad B=\sum_j a_j D t_j(x),\quad D_0=D-B,
\quad \ell_j=\operatorname{pr}_j\circ R\circ D_0.
\]

Use a type annotation on `ContinuousLinearMap.proj j` to fix the finite coefficient function space. Every ℓ_j is continuous linear even when X is infinite dimensional. Evaluation on a direction h and the same pointwise right-inverse equation give
\[
\sum_j\ell_j\otimes t_j(x)=D_0.
\]
Therefore the finite sum of Φ_j(a_j,ℓ_j) has value v and derivative B + D₀ = D. Each summand belongs to U, so its sum does too. Equality of the two coordinates can be transported with the linear projections and `map_sum`.

For evaluation of a finite sum of continuous linear maps, use `_root_.sum_apply Finset.univ G h`. The alias `ContinuousLinearMap.sum_apply` is deprecated at this pin and would create an avoidable strict-mode warning. This is an API-preparation finding, not a compiler observation about T19.

### FJP4: the frozen anonymous observer

When both indices are Fintype, apply finite linear synthesis once to the joint target (v,D). It produces one coefficient array c. Apply the two product projections to that same synthesis equation.

For each p, differentiability of the actual product follows from `(hs p.1).smul (ht p.2)`. Then `fderiv_fun_sum` with explicit `Finset.univ` and `fderiv_fun_const_smul` identify the derivative coordinate with the actual derivative of
\[
u_c(y)=\sum_{p=(i,j)}c_p\,s_i(y)t_j(y).
\]
No second coefficient choice is made, and no prescribed formal jet is substituted for this derivative.

The producer can have meaningful inputs on infinite-dimensional X using an infinite scalar family. In the observer, finite ι and joint scalar spanning imply that finitely many covectors span the continuous dual; the continuous dual separates points of a real normed space, so those inputs themselves force X to be finite dimensional. This is an applicability boundary of the conditional observer, not a new hypothesis to add to either header.

## 2. Supplemental public-import witnesses

The registered producer imports remain `Mathlib.Analysis.Calculus.FDeriv.Mul` and `Mathlib.Topology.Algebra.Module.FiniteDimension`. The following existing APIs are reachable from the second root by public imports.

| APIs | Number of edges in the checked path | Path after Mathlib.Topology.Algebra.Module.FiniteDimension |
|---|---:|---|
| LinearMap.fst, snd, prod | 4 | Module.Simple → Module.Basic → LinearAlgebra.Pi → LinearAlgebra.Prod |
| LinearMap.smulRight | 6 | RingTheory.Finiteness.Cofinite → RingTheory.Noetherian.Basic → LinearAlgebra.Finsupp.Pi → LinearAlgebra.Finsupp.LSum → Algebra.Module.Equiv.Basic → Algebra.Module.LinearMap.End |
| _root_.sum_apply | 6 | Module.Simple → Module.Basic → LinearAlgebra.Pi → Algebra.BigOperators.GroupWithZero.Action → Algebra.BigOperators.Finprod → Algebra.BigOperators.Pi |

The three paths use 14 distinct source files and 13 distinct edges. Three files already occurred in the initial 33-file witness inventory; eleven are supplemental reads. All are fixed at Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The 14 complete texts total 306,746 UTF-8 bytes; the eleven new texts total 249,890 bytes. The supplement records exact parent-line witnesses and file hashes. It is not a claim that any new local object has been built.

`sum_apply` is generated by the additive translation of the root `prod_apply` declaration in [Algebra/BigOperators/Pi](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Pi.lean). Its explicit argument order is the finite set, family of function-like objects, then evaluation point. The product linear maps are in [LinearAlgebra/Prod](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Prod.lean); scalar-valued `smulRight` is in [LinearMap/End](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Module/LinearMap/End.lean).

## 3. The parameter derivative required by the existing incidence API

The inner material derivative and outer parameter derivative must be distinguished. This section describes a consumer argument, not an additional claimed public theorem.

For fixed x and finite I = ι × κ, let C = I → ℝ and
\[
g_p(y)=s_{p_1}(y)t_{p_2}(y),\quad
j_p=(g_p(x),D_y g_p(x)),\quad
Q=(\operatorname{Fintype.linearCombination}(j))^{\mathrm{continuous}}.
\]

Define the actual coefficient function
\[
J_x(c)=\bigl(u_c(x),D_yu_c(x)\bigr).
\]

First prove the full function equality J_x = Q. It follows pointwise in c from the same finite-sum differentiation used by the observer. Continuity of the linear synthesis map follows from finite dimensionality of its coefficient domain. Now differentiate this function equality in c. [ContinuousLinearMap.fderiv](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Linear.lean) gives D_c J_x(c₀) = Q for every c₀. T19's span conclusion makes Q onto.

This argument pays the actual parameter-derivative hypothesis of `fixedMarkJetIncidenceProjectionNull`; surjectivity of J_x as a function alone would not pay it. A fixed differentiable background u₀ adds the constant joint jet j₀(x), so the parameter derivative remains Q. Joint smoothness as x varies is a separate hypothesis; the pointwise differentiability assumptions of T19 do not imply it.

The existing `surjective_fderiv_namedAffineJetAt` is a source-level example of this whole-function-identification method. Its input is the original scalar family, so it does not directly replace the moving-vector product construction. The generic `fixedMarkJetIncidenceProjectionNull` is the appropriate downstream interface; the more specialized `affineAtlasIncidenceProjectionNull` fixes the original scalar atlas jet family in its type.

## 4. Reuse the joint value-and-rank incidence

The relevant fixed manuscript is [60a95780, reference construction](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex). Reference L15 concerns lines 100–107; L16 concerns lines 102–107 and 122–124. Let d be the material dimension and r the target bundle rank. For a bad derivative rank k < r, with d ≥ r, the joint zero-value/rank layer has codimension
\[
c_k=r+(r-k)(d-k)
    =d+1+(r-k-1)(d-k+1)\ge d+1.
\]

| Application | d | r | Least bad codimension |
|---|---:|---:|---:|
| A normal section, L15 | n | n | n+1 |
| A normal-section homotopy, L16 | n+1 | n | n+2 |
| The full intersection difference homotopy | 2n+1 | 2n | 2n+2 |

The r zero-value conditions supply the first summand. The existing `rectangularRankBadProjectionNull` only counts the Schur matrix block. Its dimension hypothesis cannot be substituted for this joint one.

### The concrete NormalJetChart fields

Use the same actual parameter space P = Fin p → ℝ for every material chart and every pivot. At a k-pivot, take the jet target
\[
J=(\mathrm{Fin}\ r\to\mathbb R)
   \times\operatorname{RectangularData}\ k\ (r-k)\ (d-k).
\]
A single material chart chooses coordinates for the true derivative and independently orders its rows and columns. The parameter coordinates remain fixed.

Choose the ancillary space B = ℝ with ancillary function identically zero. Put both the value b and the entire derivative data A in the variable jet. The normal equation is
\[
E(\_,(b,A))=(b,\operatorname{rectangularNormal}(A)).
\]
Use the open set where the chosen k by k pivot determinant is nonzero. Its normal target has dimension r + (r−k)(d−k). The incidence consists of the actual parameter/mark pairs whose value vanishes, whose pivot is valid, and whose derivative rank is at most k.

[rectangularNormalChartSpec](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/RectangularSchurNormal.lean) already supplies the Schur equation, derivative surjectivity and normal rank. Its companion `fderiv_rectangularNormal_vertical` sends a direction with fixed pivot/off-diagonal blocks and free bottom-right block to that free block. Together with the identity derivative in b, it lifts each target pair (δb,δfree) by the corresponding independent value and free-block directions.

Take `C.tangent` to be the actual derivative kernel. Rank-nullity for the derivative restricted to the J direction supplies `C.verticalCodim` with codimension c_k. The zero-value variable must stay in J; treating it as ancillary would prevent the parameter lifting from changing it. The strict arithmetic condition `Module.finrank ℝ X < c_k` supplies `C.hostDim`.

An effective way to avoid natural-number subtraction corner cases is the inequality
\[
p+d < p+c_k \le p+\operatorname{rank}(D E_{\mathrm{pulled\ back}}).
\]
This is exactly the form used by the existing local-projection API. An unqualified Lean statement `p + d - c_k < p` would be false for p = 0 because Nat subtraction truncates. At a nonempty incidence, the assumed parameter surjectivity gives the appropriate rank bounds; if those cannot hold, the incidence is empty. For r = 0 there is no bad index k < r.

### The cover already has an algebraic input

[existsInvertibleRectangularPivot](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/RectangularMinorCover.lean) gives a nonzero minor at the actual matrix rank, including the unique empty minor at rank zero. Its row and column embeddings are independently selected; no symmetry or common row/column index set is assumed.

On a valid k-pivot chart, invertibility already implies rank at least k. Thus rank at most k and the Schur equation describe the rank-exactly-k layer there. Points of lower rank are covered using their own smaller pivots. At k = 0, the empty determinant is 1 and the Schur map is the whole derivative matrix; the joint equation is value = 0 and derivative = 0.

The remaining geometric cover proof applies this existing minor certificate to the same actual derivative read from the chosen global family, extends the chosen row and column embeddings to block coordinates, and proves membership in the particular incidence. The algebraic existence of a suitable minor is already available. Taking all finitely many ranks and pivot choices causes no difficulty for a null union.

### Existing projection and common-election endpoints

The generic declaration [fixedMarkJetIncidenceProjectionNull](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/ActualJetIncidence.lean) accepts:

1. the actual NormalJetChart certificate;
2. `ContDiffOn ℝ ∞ jet (univ ×ˢ C.host)`;
3. surjectivity of the actual parameter derivative at each incidence point.

It yields `volume (Prod.fst '' C.incidence) = 0`. The call chain is already written:
`fixedMarkJetIncidenceProjectionNull` → `ancillaryIncidenceProjectionNull` → pinned GlobalEmbedding local high-rank projection nullity and countable local-to-global nullity.

The pinned [avoidance_euclidean_local_projection_null](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/AvoidanceEuclideanLocalNull.lean) projects the equation to its actual derivative image, uses an actual local regular-level graph, and then applies a lower-dimensional differentiable-image nullity theorem. The latter uses Hausdorff dimension. This chain does not require a general unequal-dimension Sard theorem. [avoidance_image_null_of_locally_null](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/AvoidanceCountableLocalNull.lean) works for an arbitrary relevant set in a second-countable source.

After a finite or countable family of such charts has been placed over the same P and the same `volume`, use [existsAvoidingCountableNull](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/CommonElection.lean). It gives one point of any positive-measure parameter region avoiding every projected bad set. Neither the incidence sets nor their projections need an additional measurability assumption.

For a prescribed positive-radius ball, [Metric.measure_ball_pos](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/OpenPos.lean) gives the required positivity for `volume : Measure (Fin p → ℝ)`. The finite-product instance and `volume_pi_eq_dirac` also cover p = 0. For an arbitrary nonempty open region, use `hU.measure_pos volume hne`.

Choose the finite global scalar and vector dictionaries before choosing the material point. Reindex their single product coefficient array once by Fin p, and use that same actual parameterization in every chart. Different charts may have different material and jet coordinate spaces. They cannot each elect unrelated coefficient arrays. A concrete bad-set containment in the union of these projections is still required.

The number p may depend on the fixed manifold, finite atlas and chosen generating sections. The strict inequality comes from d < c_k and is independent of that number. This argument supplies no numerical value for the paper's absolute n₀.

## 5. Relative time, collars and the two Sard routes

For a section homotopy on M × I, a fixed spatial scalar dictionary alone cannot independently prescribe the time derivative. The fixed doubled dictionary
\[
\{\psi_i(y),\ t\psi_i(y)\}
\]
does: at a fixed t₀, the combination (t−t₀)ψ_i has zero value and zero spatial derivative and time derivative ψ_i. Joint spatial scalar spanning supplies the required values. The doubled list is selected once for the whole family.

Choose a smooth time cutoff η which is identically zero on fixed endpoint collars and positive on the region requiring perturbation. At a point with a = η > 0 and β = dη, multiplication by η sends a vector jet to
\[
(v,D)\longmapsto (av,\ aD+\beta\otimes v).
\]
Its inverse is
\[
(w,B)\longmapsto (a^{-1}w,\ a^{-1}B-a^{-2}\beta\otimes w).
\]
This is a pointwise statement; the null-incidence argument does not require a uniform bound on 1/η near the collars.

Every point at which η vanishes must already be handled by the background transversality argument. On a fixed collar, η and dη vanish, so the family preserves the original values and derivatives, including the boundary restriction. A nonnegative smooth cutoff that also vanished at an untreated interior zero with zero background derivative would leave that nontransverse jet unchanged for every coefficient. The original construction can choose η to avoid this obstruction.

If an additional buffer condition must hold for every parameter in one chosen small ball, prove a uniform bound on that specific buffer. On a compact buffer where the background is transverse, finitely many compact coordinate pieces have joint-jet images disjoint from the closed bad set. Their positive separation and the C¹ bounds of the fixed finite perturbation family, including dη times its values, produce one sufficiently small coefficient radius. This extra estimate is needed for uniform buffer preservation, not for the pointwise inverse above. On collars where η is identically zero, preservation is exact.

The boundaryless atlas APIs should be used on open interior time charts. Endpoint collars carry the boundary conditions separately; one must not silently apply a boundaryless manifold theorem to the closed interval.

### What happens if only the second map is perturbed?

For the parity homotopy, the material domain is M × M × I and the target is ℝ^(2n). Varying the second map does not vary the first-variable derivative columns. It therefore does not usually supply the full joint-jet surjectivity used above.

A separate, mathematically valid route keeps the actual difference of two maps. After fixing endpoint collars, write D₀(x,y,t) = i(x) − F_t(y), and take η positive away from the preserved collars. On η > 0 define K = D₀/η. For a regular value a of K, perturb the second map to F_t(y) + η(t)a. The new difference is η(K−a), and at each zero its derivative is η dK. Classical Sard for the smooth map of dimensions 2n+1 → 2n supplies arbitrarily small regular values; endpoint collars remain transverse or have no zeros. This argument needs the general Sard statement, and the equal-dimensional Jacobian result alone does not prove it.

The same distinction applies to the normal-section homotopy: a universal family that spans the value directions can use parameter Sard directly, while full-jet avoidance uses the stronger jet input and the already available strict-codimension projection framework. The two routes have different inputs. A missing full-jet lift when only the second map varies does not disprove the direct Sard route.

The original Reference [L16 obligation](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/be6b16f83b173e95ffd2b25a2a9f6f7817352429/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md) explicitly proposed perturbing the entire difference map for parity; its intermediate values need not remain a difference of separately parameterized maps. [Reference's publication record 7416459668](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7416459668) identifies that document. This is original-owner planning evidence, not authorization for B10 to implement that path or a claim that the final route has been selected.

## 6. Global cases and the first open geometric inputs

The finite global generating sections may be dependent and vanish outside their supports. Their use does not assume a trivial normal bundle. Bundle chart changes alter the derivative by a term involving the value; at a zero that extra term vanishes, so the surjective derivative condition is intrinsic. These rank arguments do not require an orientation.

The signed zero count in manuscript lines 98–105 uses the specified identification of the base and normal orientation systems. The intersection-parity argument in lines 111–125 only uses the parity of the boundary of a compact one-manifold. Since line 96 fixes a connected component, that parity argument can be applied separately on each component product. Compactness gives finitely many open-and-closed components, so the componentwise constructions can be combined. The empty manifold remains a separate vacuous case.

The original owners still need to supply the same global finite scalar family and actual normal generating sections, their joint smoothness, the affine parameter-readout equality, genuine zero-plus-Schur chart certificates, the chart-cover containment, and relative endpoint control. For L15, compactness and isolated nondegenerate zeros give a finite zero set. For the L16 homotopies, the transverse zero locus is a compact one-manifold, with boundary in the end slices. The oriented index and cobordism steps remain separate. This guide identifies reusable interfaces for those steps and does not mark any of them closed.

## 7. Historical verification of the reused geometric interfaces

The supplementary inventory links the original source publication, its source manifest and the current immutable source at 5ebd18f3. The five inspected module texts and Git blobs agree in all three locations.

| Module | Original source publication | Published execution evidence |
|---|---|---|
| CommonElection | 0577312e4abd5a7891a4d02c24dfb2584d6b885b | Post-download `lake env lean -j 1` exited 0; the native output includes existsAvoidingCountableNull. |
| AncillaryIncidenceNull | b600df275dbe66f9e226c9624fccff4a675da652 | Post-download `lake env lean -j 1` exited 0; its one native query has only the three standard axioms. |
| ActualJetIncidence | 7c87af783eb40ece65e29c1cc7613d656a7ad982 | The successful second AffineJetElection build explicitly built this module and printed both native queries. The later aggregate query and source audit also cover it. |
| RectangularMinorCover | 7c87af783eb40ece65e29c1cc7613d656a7ad982 | The second targeted build exited 0; its native query and the final source/axiom audit cover the matching source. |
| RectangularSchurNormal | 7c87af783eb40ece65e29c1cc7613d656a7ad982 | The fifth targeted build exited 0 with an unused-simp-argument warning. Its four native queries and the final source/axiom audit cover the matching source. |

These are the original publisher's historical commands, not current B10 executions. Individual command receipts contain commands, timestamps and exits; the separate validation manifests and remote readback reports supply the source-SHA binding. Root independently fetched the five original publication texts and compared them to the present five texts and manifest records.

The first AffineJetElection attempt failed in an earlier ActualJetIncidence body. Its raw output contains the resulting `sorryAx`; that failure is preserved and is not accepted as a proof. The second attempt and final published-source aggregate have the accepted outputs. The Schur warning and legacy-import warnings are also retained; their successful historical builds are not described as warning-free strict builds.

The final third-package native log contains 73 declarations: 65 use propext, Classical.choice and Quot.sound; six use propext and Quot.sound; two use no axioms. The seven relevant ActualJetIncidence, minor and Schur declarations each use the three standard axioms. The published source-audit receipt reports 25 source hashes matched. Its base ef570d1f5bb2ca74c629aa33afaaa25e8b718094 is the pre-publication parent, not the source publication commit.

The reusable history is accessible in [the original continuation logs](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/Logs), [Validation3.json](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/Validation3.json), and the first two [publication](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/Publication0577.json) [receipts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5ebd18f357e07942814540c1f33176b36b0c1d87/CriticalEmbedding/Coefficients/Continuation/PublicationB600.json). No current T19 success or current geometry build is inferred from them.

## 8. Recovery and implementation order

Keep the two frozen T19 source contracts and the four intended compiler gates unchanged. On recovery of the same executor, first inspect the original queued T18 post-publication attempt and all surviving raw logs; its exit result is still unknown. Then synchronize actual current main without replacing unpublished local work, recheck claims and the immutable source inputs, and implement the one registered producer and its one anonymous observer.

Use the original shared build lock and one Lean thread. Preserve each attempted source and raw failure before adjusting a proof. Verify the complete producer type and actual axiom dependencies after strict compilation. The downstream guide can then be handed to the original owners with the actual T19 compile receipt. It supplies neither a new global theorem assumption nor a substitute for an end-to-end proof of Theorem 1.
