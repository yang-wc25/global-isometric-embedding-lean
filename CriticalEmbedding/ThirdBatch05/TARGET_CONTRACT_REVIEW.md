# The prescribed-metric endpoint contract

The public entry imports `CriticalEmbedding.Foundations.Target`. Its proposition quantifies the dimension threshold before the manifold and its independently prescribed metric. A single witness must realize that metric and give a smooth embedding into exactly `n * (n + 1) / 2` Euclidean coordinates. The fresh build elaborated this proposition. A proof of the existential statement remains open. [Public entry](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/eec8e0561ac6299fbdd98d447f60ca8b032091f7/CriticalEmbedding.lean) · [Target source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/eec8e0561ac6299fbdd98d447f60ca8b032091f7/CriticalEmbedding/Foundations/Target.lean)

The comparison uses manuscript commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Line 22 states the theorem, line 25 defines a closed manifold as compact without boundary, and lines 17 and 48 give the Euclidean dimension. The reviewed `Target.lean` has Git blob `ed0881b479ad7be23df395174b1b3fe962363e71`. [Manuscript, lines 17–49](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L17-L49)

## Public definitions

The definitions are in namespace `CriticalEmbedding` with universe variable `u`.

```lean
def criticalDim (n : ℕ) : ℕ := n * (n + 1) / 2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def PrescribedMetricAt (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M],
    ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)),
      ∃ F : M → E (criticalDim n),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧
        IsEmbedding F ∧
        (∀ x : M, Function.Injective
          (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
          (fun x => (g.inner x).toLinearMap₁₂)

def PrescribedMetricTarget : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → PrescribedMetricAt.{u} n
```

## Threshold and manifolds

For each source universe `u`, one `n₀` must work for every subsequent choice of `n`, `M` and `g`. Natural numbers suffice for a tail of nonnegative manifold dimensions. Consecutive integers have even product, so the natural-number division in `criticalDim` gives the exact integer in the manuscript. The universe parameter belongs to the Lean declaration. Its existential quantifier does not itself exhibit a numerical constant or identify witnesses across universe instantiations. A proof with a single universe-independent numerical witness would give that identification directly.

The source is a compact Hausdorff smooth manifold modeled on Euclidean `n`-space, with every point interior. Compactness also gives sigma-compactness. The Euclidean model is second countable, so `ChartedSpace.secondCountable_of_sigmaCompact` gives a second-countable source. These hypotheses allow disconnected manifolds, nonorientable manifolds and an empty manifold. There is no global choice of tangent frame, orientation, connected component or point in the signature. Mathlib's boundaryless predicate includes an instance for an empty space. [Boundaryless manifold definition and empty case](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L165-L196) · [Second countability](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ChartedSpace.lean#L225-L240)

## The prescribed metric and its realization

The pinned Mathlib definition of `ContMDiffRiemannianMetric` supplies a continuous bilinear form on each tangent fiber, symmetry, strict positivity on each nonzero vector, boundedness of its unit ball, and smooth dependence as a bilinear-form section. The unit-ball condition is pointwise in the fiber. For a positive-dimensional finite-dimensional fiber, the continuous positive quadratic form has a positive minimum on the compact unit sphere of any chosen model norm. Homogeneity then bounds the metric unit ball in that norm. In a zero-dimensional fiber the unit ball is bounded as well. This condition requires no fixed bound across points, manifolds or metrics. [Pinned metric fields](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L239-L252)

The imported `GlobalEmbedding.Paper.inducedMetric` at commit `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, blob `e400be1d6a55ae45ca2fcb341842f470d1cb16c5`, builds the actual form from `mfderiv F x`. It identifies the Euclidean tangent space at `F x` with the Euclidean model by `tangentSpaceCastModel`, then composes the real inner product on both arguments with this same differential. The pointwise evaluation lemma `inducedMetric_apply` unfolds by `rfl`. Equality to `(g.inner x).toLinearMap₁₂` therefore enforces equality for every point and every pair of tangent vectors. Smoothness, differential injectivity and topological embedding all refer to this same `F`. Mathlib's `IsEmbedding` includes injectivity and the induced source topology. [Induced metric and evaluation](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/InducedMetric.lean#L40-L60) · [Topological embedding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Defs/Induced.lean#L130-L149)

The earlier fresh-prefix run returned exit 0 for both `Foundations.Target` and `CriticalEmbedding`, using a new output directory that excluded the author's project objects. That evidence supersedes the target file's historical comment about elaboration being pending. The eighteen axiom queries belonged to the local marked-root and equator declarations. The public target still requires a proof term with the quantified threshold and embedding witness. [Fresh Target receipt](verification/independent-18-01/CriticalEmbedding__Foundations__Target.json) · [Fresh public entry receipt](verification/independent-18-01/CriticalEmbedding.json)
