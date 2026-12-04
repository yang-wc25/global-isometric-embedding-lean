# Window 8: correction of the complete metric

**Public interfaces not frozen; independent proof development continues.** This package proposes the Correction subgraph and proves its available analytic, polynomial and physical-transfer leaves. The finite correction theorem Q04 and the prescribed-metric embedding theorem are not proved here. The public entry point, shared definitions, Lake configuration and root dependency graph are unchanged.

The source is `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The primary interval is 2508–3291. Its actual geometric inputs and convergence consumers remain explicit.

## Reviewable package

| File | Contents |
|---|---|
| [PROOF_BLUEPRINT.md](Phase1/PROOF_BLUEPRINT.md) | 22 intermediate nodes and 16 analytic leaves, precise TeX intervals, proposed signatures, quantified bounds and the proof route at the first unclosed analytic step. |
| [dependencies.json](Phase1/dependencies.json) | Acyclic 38-node, 106-edge refinement, including the actual P05 predecessor of Q02.04; external inputs, downstream consumers and high-fan-out nodes. This is a proposal for the coordinator, not a replacement for the shared DAG. |
| [REUSE_AUDIT.md](Phase1/REUSE_AUDIT.md) | Actual declarations, immutable revisions, license evidence, import boundaries and separate upstream build evidence. Includes the located local JanetCartan project and its corank-one limitation. |
| [INDEPENDENT_AUDIT.md](Phase1/INDEPENDENT_AUDIT.md) | Independent checks of geometry, Gaussian domains, support, signs, sampling, uniform constants, smooth square roots and the same actual map. |
| [InterfaceChecks.lean](Phase1/InterfaceChecks.lean) | Candidate symmetric tensor and actual residual definitions, plus checks of existing proved declarations. It states no finite-return theorem. |
| [AlgebraChecks.lean](Phase1/AlgebraChecks.lean) | Two isolated Phase 1 kernel checks: the shifted spectral floor and the exact finite algebraic residual. These do not construct the analytic inverse. |
| [TransferChecks.lean](Phase1/TransferChecks.lean) | Two checked whole-tensor identities for the same actual increment and the original normalized metric defect. Physical chart transport and the finite solver remain separate. |
| [BUILD_STATUS.md](Phase1/BUILD_STATUS.md) | Exact commands, source versions and outcomes. Successful checks, interrupted attempts and unproved obligations are distinguished. |
| [PUBLICATION_RECEIPT.md](Phase1/PUBLICATION_RECEIPT.md) | Immutable source commit, all-file readback and actual postpublication compilation/axiom logs. |
| [CONTINUATION_PROOFS.md](Phase1/CONTINUATION_PROOFS.md) | First continuation snapshot at `5905863e`: 37 proved physical, quartic and occupation-sequence statements, with immutable historical manifest and actual receipts. |
| [CONTINUATION2_PROOFS.md](Phase1/CONTINUATION2_PROOFS.md) | Same quartic position at velocity order k+2 and complete residual order k; actual physical all-order transfer; finite Hermite synthesis and actual polynomial curl inverse. Exact current sources and replay are recorded in the second manifest. |
| [CONTINUATION2_AUDIT.md](Phase1/CONTINUATION2_AUDIT.md) | Independent checks of actual maps, derivative grades, complete tensor products, total exponent losses, finite inverse hypotheses and the unclosed complex-unitary/Schwartz bridge. |

## Two checked algebraic leaves

For the fixed sampled ratio, condition (A) at `j = p+1`, `i = q+1` implies

\[
 |(p+1)\lambda_+ +(q+1)\lambda_-|
 \ge |\lambda_-|\,\varepsilon/(p+1)^2>0.
\]

`shiftedCurlFloor_of_diophantine` proves this over any linearly ordered field with the stated positive epsilon, negative eigenvalue and ratio identity. A compact uniform bound on the negative eigenvalue and the physical Schwartz estimates remain separate obligations.

For linear maps `P : V → W` and `R : W → V`, set `E = 1 - P ∘ R` and `R_L = R ∘ ∑_{j<L} E^j`. The second kernel check proves

\[
 P\circ R_L=1-E^L
\]

for every natural `L`, including zero. It uses the existing noncommutative geometric-sum identity. It assumes no norm, completeness or infinite convergence. Applying it to Q01 still requires the actual operator, finite input-grade losses, cutoffs and normal reconstruction.

## Checked actual metric transfer

`normalized_actual_metric_transfer` and `actual_metric_transfer_comparisonResidual` use the actual manifold `inducedMetric`. For smooth maps F, Fbar, Werr and V with `F - Fbar = μ • Werr` and nonzero μ, the same update `F + μ • V` satisfies

\[
\mu^{-2}(g-\gamma(F+\mu V))
=\mu^{-2}(g-\gamma(F))
 -\mu^{-1}\operatorname{Cross}(\bar F,V)
 -\gamma(V)-\operatorname{Cross}(W_{\rm err},V).
\]

Here `Cross` is the full sum of the two mixed inner products, hence twice the symmetrized contraction. Identifying the incoming actual defect as `h D` rewrites the right side as `h (D-Dbar) + comparisonResidual h μ Dbar Fbar V - Cross(Werr,V)`. The equality is of the entire tangent-space bilinear form at every point; no updated metric or error estimate is a premise. Taking Werr = W - S_b W gives the algebraic identity of TeX 3278–3288.

Both public proof terms have only the three standard Lean axioms. These are identities for the normalized maps; applying the paper's analytic bounds still requires the actual physical/native transport. The physical position increment is s μ V. The source-coordinate pullback and the rescaled given metric must accompany that conversion. This proof neither constructs the Q04 displacement nor proves its estimates.

## Boundaries to freeze

1. **Actual tensors and maps.** Use the `mfderiv`-based induced metric, the same ambient map and a common transported fiber metric. The demand is symmetric. The smoothing adapter must preserve that symmetry. A global tangent or normal frame is not an input.
2. **Geometric coefficient class.** I04/P04 must construct the actual rank, ordinary corank-two charts, compatible Gaussian data, two-sided menus, ratio and finite-type bounds of 2520–2573. Include the actual reconstruction coefficients and their stated material derivative bounds. Inherit `0 < s, μ ≤ 1` and the strict spectral/Gram lower bounds. Initial constants cannot depend on late inverse scales, an inverse strength bound or the total number of charts.
3. **One linear response per fixed site.** A separate existential solution for every forcing does not preserve the phase tags needed by Q04. The proposed Q01 output is one complex-linear map on all physical Schwartz data, with controlled loss to a finite higher input seminorm. Negative labels use conjugation of this chosen operator.
4. **Uniform finite estimate.** The admitted low class, finite input ceilings, parameter choices and constant must precede the actual small amplitude and inputs in that class. Both estimates use one real global smooth displacement. The late derivative grade may increase constants and input orders, without increasing the count of loss-bearing forced inverses.
5. **Original history.** Q04 must hand L03 the exact difference between the same increment at the smoothed comparison and at the actual iterate. The term `-2 G(d(W-S_b W), dV)` is indispensable. The old `Offline.inducedMetric_actual_update` is a candidate for this algebraic bridge; its acceptance status is recorded separately from its proof check.

The principal analytic obligation still missing as a Lean declaration is the two-row Gaussian/Schwartz right inverse in 2660–2711. Its completion requires polynomial density in Gaussian L², both directions of the occupation-grade/physical-Schwartz comparison, diagonal division and a compatible gradient primitive. The local project's nearest cofactor inverse assumes a nonzero adjugate entry, which fails at the corank-two points used here. The blueprint does not substitute that inverse or the old parallelizable endpoint.

## Coordination

The baseline was first read at `349ac48fa159f454cdab696d10c332cbfcc2e09e` and updated to the real main `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` with its resolved manifest, then synchronized with Foundations at `88a480c880f0e77c33557b1231b2a0d4f98f9d0a` and Convergence at `7c99b985a69323ae05c52f1eee903bcb1fd18e6b` before publication. The initial ownership claim is [Issue #1, comment 7415639454](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415639454). The geometry/convergence handoff and resource coordination are recorded in the same issue.

Exactly three direct `gpt-6.2-astra` / `ultra` agents worked on reuse, the proof subgraph and independent review. No descendant or scheduled task was created. Only this directory is submitted. The next shared integration requires the coordinator's review and freeze of the concrete interfaces and dependency edges above.
