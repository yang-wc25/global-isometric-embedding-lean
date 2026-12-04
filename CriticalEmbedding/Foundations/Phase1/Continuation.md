# Foundations #1/10: continued geometric proofs

This is an increment to the already published Phase1 package, not a replacement
of its reuse inventory. Base main: `30676dd7be8eb291d098ab7e43e70dc29ea32e38`.
The paper remains fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`.
Only `CriticalEmbedding/Foundations/` is owned. The public DAG remains unfrozen;
the public target, entry modules, Lake configuration and DAG are unchanged.

## Actual additions in this increment

| Module | Proved content | Paper use |
| --- | --- | --- |
| `BundleSmooth` | Scalar evaluations in the actual inverse chart recover a smooth section of the bilinear-form bundle; inverse-chart constant vectors are local smooth sections. | TeX 25, 29–35, 2514: fixed smooth stress metric. |
| `KernelBundle` | An actual supported-kernel parametrization has the fixed center projection as inverse; at a surjective center it gives local continuous linear equivalences, smooth ambient frames, and a homeomorphism of the actual kernel total-space subset. | TeX 29–35, 772–775, 2523–2527: constant-rank kernels. |
| `KernelAtlas` | Rank-nullity supplies one model dimension; the actual dependent fibers `(B x).ker` carry a vector prebundle with smooth chart transitions. | The local-to-global kernel-bundle step for a family in fixed source and target Hilbert spaces. |
| `ProjectionDerivative` | Differentiates actual splitting identities; handles changing row presentations; constructs the Gram right inverse; differentiates the actual orthogonal kernel projection; retains the extra derivative term for changing coordinates; gives the adjoint pairing for local kernel continuations. | TeX 1927–1939, 2514–2527. |

`KernelAtlas` does not posit a global frame. Its common model is
`Fin (finrank S - finrank W) → ℝ`; each point has its own graph neighborhood.
The total-space fiber is the original kernel subtype, and the inducing-topology
condition is proved from its continuous linear chart equivalence.
The source and target here are fixed Hilbert spaces. Passing to a nontrivial
stress source bundle is a further construction, not a consequence claimed by
renaming this fixed-space result.

For the projection derivative, the most general proved leaf requires only
local identities `B P = 0`, `P² = P` and a splitting `id - P = R B` at the base
point. For `Q` in the kernel it yields `DP[k] Q = -R (DB[k] Q)`.
The actual orthogonal-projection specialization uses the Gram right inverse.
Under `P'(y) T(y) = T(y) P(y)`, the proved formula is
`DP'[k](T Q) = T(DP[k] Q) + (id - P')(DT[k] Q)`.
It makes no orthogonality or constancy assumption on the change of coordinates.

## Actual verification

Runtime: Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The existing dependency pins remain mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

All four modules and `GeometricChecks` were actually compiled. The checks file
prints the dependency axioms of 25 named declarations (including the geometric
data constructions). Every printed set is contained in
`{propext, Classical.choice, Quot.sound}`; no `sorryAx` or custom axiom occurs.
This is an audit of these proved leaves, not an audit of an unproved main theorem.
Raw successful logs and the two resolved first-attempt diagnostics are under
`Logs/continuation-*.log`; `ContinuationManifest.json` records exact source blobs
and log checksums. No successful compilation is inferred merely from a type
signature elaborating.

Reproduce the selected leaves and their transitive axiom checks from the repo:

```sh
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Foundations.Phase1.GeometricChecks
LEAN_NUM_THREADS=1 lake env lean CriticalEmbedding/Foundations/Phase1/GeometricChecks.lean
```

## First open geometric nodes and continued work

The first open stress-metric node at this checkpoint is a construction

```lean
stressRiemannianMetric
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
  ContMDiffRiemannianMetric I ∞ (SymmetricSquare E) (stressBundleCore I M).Fiber
```

whose form on pure products is
`(g(u,w) * g(v,z) + g(u,z) * g(v,w)) / 2`, with continuity in the
already chosen core topology. The complete dual metric, its inverse Hom section,
and projections relative to this same metric must then be verified. This is
being implemented in the same owned path; it is not an added hypothesis.

For the nontrivial kernel bundle the next precise input is an actual smooth
section `L x : E x →L[ℝ] D x` that is surjective at each point. Its chart form is
`d_i(x) ∘ L(x) ∘ s_i(x)⁻¹`; kernel overlap operators must include the genuine
domain coordinate change. The geometric construction and surjectivity of the
paper's prescribed row morphisms remain separate dependencies of other groups.

The full fixed Theorem 1 is still unproved. Its absolute threshold, arbitrary
closed manifold (including empty, disconnected and nonorientable cases),
independently prescribed metric, one physical embedding and exact critical
target dimension are unchanged. Continued work proceeds beyond this checkpoint;
it does not wait for a public import freeze before proving isolated leaves.

## Continuation 2: the stress metric and nontrivial kernel construction

The first open metric node above has now been closed in actual Lean proofs.
`StressMetric` defines the form induced by the independently supplied tangent
metric, proves positivity and boundedness in the original core topology, and
constructs its actual Riesz equivalence. `StressGeometry` proves the whole
bilinear Hom section smooth by actual inverse charts and quotient/tensor
induction, constructs `stressRiemannianMetric g`, and proves that both Riesz
`flat` and its inverse `sharp` are smooth Hom-bundle sections.
`StressDual` constructs `stressDualRiemannianMetric g` without an additional
smoothness premise, and identifies its values on Riesz images with the same
primal metric. These are genuine smooth metrics, not propositions naming
metrics or assumptions that such metrics exist.

`BundleKernel` now constructs the actual dependent kernel prebundle of a
smooth, fiberwise surjective Hom section between possibly nontrivial bundles.
Its local coordinate row is `d_i ∘ L ∘ s_i⁻¹`; on overlaps its transition
explicitly uses the source bundle coordinate change. Thus this construction
closes the earlier limitation to a family on fixed source and target spaces.
It does not prove that the paper's selected geometric row is surjective.

`ProjectionGeometry` additionally proves the complete second-derivative
coordinate formula for the phase and the matching extra Hessian term for a
true contravariant symmetric-square stress. The stress identity uses the actual
symmetric-square coordinate map and its contraction naturality. The covector
null condition is imposed only at the marked point.

The relevant successful build logs are `continuation-stress-geometry-build-04.log`
(2883 jobs, including the separately built StressMetric),
`continuation-stress-dual-build-01.log` (2884),
`continuation-bundle-kernel-build-04.log` (2612), and
`continuation-projection-geometry-build-03.log` (2600).
`StressKernelChecks.lean` explicitly prints the axioms of all 55 public
declarations in these five modules. The actual build completed successfully (2905 jobs), and all 55 named declarations were independently matched against its log and use only `propext`, `Classical.choice`, and `Quot.sound`. The log includes replayed earlier checks; the 55 count refers precisely to the new requested names. `Continuation2Manifest.json` records source blobs and raw-log hashes.

The next precise Foundations nodes are the smooth inclusion of the actual
kernel subbundle, restriction of the same stress metric to that kernel, and
the smooth metric-weighted projection in the actual bundle coordinates.
The formula being implemented in fixed coordinates is
`P = id - H⁻¹ B* (B H⁻¹ B*)⁻¹ B`, where `B*` is the strong-dual transpose
and `H` is the same Riesz map. Its coordinate changes must transport `H`
as a metric, rather than assume that ordinary atlas maps are isometries.
The ambient-valued actual true second form is also being bridged to the
nontrivial stress core. All are isolated Foundations leaves; concrete row
rank, installation, finite return and full convergence remain global dependencies.
