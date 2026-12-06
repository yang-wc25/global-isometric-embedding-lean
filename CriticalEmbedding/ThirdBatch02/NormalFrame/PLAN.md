# C02-NP: a real normal pair on a prescribed ball

Status: phase one, exact interface frozen; no Lean implementation or native result at registration.
Extends the existing Reference L44/H1 chain (fixed source 60a95780c6dbbfca98a43b67b6837965cf17ff1d, TeX 257–258). Only ThirdBatch02/NormalFrame is owned here. Reference and Installation retain the manifold construction, finite primitive iteration, existing-cover transport, and full H1 producers.

## First unfulfilled implication and repair

After the finite dictionary and amplitude supports have been fixed, choosing a local normal-frame cover afresh from the current immersion does not prove that those fixed supports lie in individual frame domains. The existing local-pair theorem permits such a fresh cover. The existing fixed-cover transport starts from an already supplied frame and a small projection gap. Neither supplies the arbitrary current immersion's frame on the prescribed ball.

For a smaller concentric ball whose closure stays in the immersion domain, use the actual normal projection along the radial path. Compactness gives one finite time mesh for every point of the prescribed ball. Existing polar transport along that mesh produces the required actual orthonormal normal pair. This leaves the preset dictionary and supports unchanged. The mesh can depend on the current immersion; this changes later derivative/frequency costs and does not change the dictionary slot count.

## Exact public interface

Only `CriticalEmbedding.ThirdBatch02.exists_smooth_orthonormal_normal_pair_on_ball` is public. File: `NormalFrame/Ball.lean`. The two vectors are in the orthogonal complement of the actual derivative of the same supplied map P. No parallelizability, bundle triviality, existing normal frame, projection-gap witness, or replacement metric is assumed.

```lean
theorem exists_smooth_orthonormal_normal_pair_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : E → F) (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hP : ContDiffOn ℝ ∞ P (Metric.ball c r))
    (hi : ∀ x ∈ Metric.ball c r, Function.Injective (fderiv ℝ P x))
    (hdim : Module.finrank ℝ E + 2 ≤ Module.finrank ℝ F) :
    ∃ e : Fin 2 → E → F,
      (∀ j, ContDiffOn ℝ ∞ (e j) (Metric.ball c s)) ∧
      ∀ x ∈ Metric.ball c s,
        (∀ j, e j x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) ∧
        Orthonormal ℝ (fun j ↦ e j x)
```

## Small dependency graph

1. NP.projection: for K(x)=(range DP(x))ᗮ, use `GlobalEmbedding.Paper.smooth_normed_frame_normal_projection` to prove actual Q(x)=K(x).starProjection smooth on the larger ball. At the center, injectivity, rank-nullity and `finrank_add_finrank_orthogonal` give dim K(c)≥2. Restrict its actual `stdOrthonormalBasis` to Fin 2.
2. NP.mesh: H(t,y)=c+t•(y−c) maps [0,1]×closedBall(c,s) into ball(c,r). Continuity of Q∘H on this compact product gives a common δ for norm distance <1/2. An integer N with 1/N<δ supplies all consecutive radial slices, uniformly in y.
3. NP.transport: for every adjacent pair, use `actualPolarOperator Qnew Qold`. Existing `contDiffOn_actualPolarOperator` gives its smooth dependence, while `actualNormalPolarEquiv_operator` identifies its action on the old fiber with the actual linear isometry into the new fiber. A finite induction transports both columns, preserving normal membership and orthonormality.
4. NP.endpoint: at time zero use normal DP(c), not the derivative of the constant composite P∘H(0,·). At time one the fiber is the actual normal DP(y). All outputs concern the same prescribed ball and the same P.
5. NP.consumer: exact-head anonymous consumer and a supported-amplitude consumer that uses the produced pair; actual complete type and `#print axioms` checks. Acceptance requires real native compilation, not this blueprint.

## Reuse and boundaries

Direct existing imports: `GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection`, `NormalPolar.Smooth`, `NormalPolar.ConstructionNormalEquiv` in the already pinned globalEmbedding package; Mathlib compactness/uniform-continuity, convex balls, and orthonormal basis APIs. No dependency or toolchain change. The current `Installation.H1LocalNormalPair` and `Installation.H1FixedCoverTransport` remain untouched and retain their existing statements. Their cover-selection and small-update hypotheses are not silently discharged by a wrapper.

At registration main 379875e23c58499afe01c5362aa7309fb4ab1fc3 was read with root and CriticalEmbedding Merkle trees, own subtree, and Issue comments through 7461938271 (702 comments with the prior 600). Existing control files/pins and original owner subtrees remain unchanged from the already reviewed snapshots. No applicable AGENTS.md or claims directory appeared. The earlier generic fixed-support transport parent is not claimed here; this new exact ball producer is the complementary leaf. Latest main and Issue will be checked again before the non-force publication.

The source may have zero dimension; F still has the stated two-dimensional normal reserve. No nonempty manifold, orientation, or connectedness assumption is introduced. This Euclidean chart result is not the global H1 iteration or the main embedding theorem.

## Execution

Same three direct agents; root alone runs Lean under the existing shared critical lock and writes main with fresh expected_sha and force=false. Build and axiom evidence will accompany accepted source. No sorry/admit/custom axiom; failed attempts remain failures. Current DK first build is still executing real fixed-pin dependencies, so no new native claim is made here.
