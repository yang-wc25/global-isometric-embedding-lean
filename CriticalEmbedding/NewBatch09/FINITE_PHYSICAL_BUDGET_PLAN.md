# FL1–2: finite budgets for the same physical residual update

## Phase one and ownership

At main `2de2f3e8d384b3edb841d19e9eaebbd993950c5c`, the 64 new foreign publication paths have been synchronized by their immutable Git blobs after the full 51-file P18 readback. Neither proposed production path exists locally or in the complete published B09 inventory. No production or compiler command for FL has run. The original three direct agents and the coordinator reviewed the complete context and statement before this plan was frozen.

| Node | Owned path | Role |
|---|---|---|
| FL1 | `Normal/FinitePhysicalBudget.lean` | proof: one public finite raw-error budget; all auxiliary calculations private |
| FL2 | `Normal/FinitePhysicalBudgetChecks.lean` | audit: full native type, exact axiom requests, independently checked boundary and sharpness consumers |

The reuse_bridge agent checks the genuine chart representatives, existing jet-budget APIs and dependency compatibility. The root coordinates fixed snapshots, all actual builds, scope synchronization and publication. No new agent or descendant is created. Other original and new-batch owners keep their actual packet, shape, probability, installation, return and Q04 nodes.

## Frozen complete context and public head

```lean
import CriticalEmbedding.NewBatch09.Normal.FinitePhysicalChange
import CriticalEmbedding.NewBatch09.GramOperators
import CriticalEmbedding.Convergence.Smoothing.TensorFieldPairings
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch08.PacketFamilyJets

noncomputable section
open Set Bundle Manifold IsManifold
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Correction.Phase1
open Installation Installation.NativeAccelerationJets

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Y" => E (criticalDim n)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)
local notation "Form" => ChartForm D

private local instance velocityNorm : NormedAddCommGroup (D →L[ℝ] Y) := inferInstance
private local instance velocitySpace : NormedSpace ℝ (D →L[ℝ] Y) := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

theorem originalResidual_range_raw_jetBudget
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (g : MetricM) (m : ℕ) (F : M → Y) (N : ℕ → M → Y)
    (T : ℕ → TensorSection (I := IM) (M := M))
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hN : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i))
    (μ : ℝ) (B : Set D) (hB : B ⊆ a.target)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (L V : ℕ → ℝ)
    (hsingle : ∀ i < m, JetBudget J δ a.target B
      (chartTensorField a (originalResidual g (F + μ • N i) -
        originalResidual g F - μ ^ 2 • T i)) (L i))
    (hvel : ∀ i < m, WeightedJetBound J δ B
      (fderiv ℝ (N i ∘ (a.symm : D → M))) (V i)) :
    JetBudget J δ a.target B
      (chartTensorField a
        (originalResidual g (F + μ • (∑ i ∈ Finset.range m, N i)) -
          originalResidual g F - μ ^ 2 • (∑ i ∈ Finset.range m, T i)))
      ((∑ i ∈ Finset.range m, L i) +
        μ ^ 2 * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i,
          (2 : ℝ) ^ J * (2 * V j * V i)))

end CriticalEmbedding.NewBatch09
```

## Dependency graph and reuse audit

Proof and reuse

1. originalResidual_range_update_eq_sum_sub_cross identifies the physical finite batch with individual changes at exactly g,F and the negative μ² triangular cross sum. Distribute the physical forcing μ² • Σ T_i and use the existing chartTensorField_add/sub/smul. A proof-local sum calculation suffices. No new public equality or tensor representation is needed.
2. For i<m, the composition of hN i with contMDiffOn_symm_of_mem_maximalAtlas ha is smooth on a.target. Its actual coordinate velocity is smooth there by fderiv_of_isOpen, hence its grade-J JetBudget combines this regularity with hvel. For j<i, TensorFieldPairings.chartTensorField_metricCrossTerm_eqOn (declared in CriticalEmbedding.Convergence.Smoothing) identifies the actual physical cross with the two orders of nativeRealInner.bilinearComp on this open target. Both terms are orderedGram applied to these same actual velocities by full two-slot extensionality. JetBudget.bilinear with norm_orderedGram_le_one gives 2^J V_j V_i in one order. JetBudget.add and commutativity give the displayed 2^J (2 V_j V_i) for the complete cross. Use the open target equality for all jets. The two different orders can differ as forms.
3. Sum all j<i and all i<m with NewBatch08.weighted_finset_sum_jet_le on the true open target, or use a private finite induction with JetBudget.add; carry ContDiffOn by finite sums. JetBudget.const_smul with -(μ²) costs μ². No independence, normalization by μ, positive μ, compactness, symmetry of T_i, closed support, bound on m or bound δ≤1 enters the statement.

Overlap and remaining input

Take B={z} for each true target point. The same declaration then accepts L_i(z),V_i(z) before the sums are compared with the desired uniform ceiling. Existing shell prices (NewBatch08.PacketShellSum, PacketShellPairSum and NativeGridCounting) can be used when the actual profiles have the corresponding hypotheses. The positive triangular sum faithfully keeps every distinct interaction and can use spatial decay. The stronger cancellation and exponent in TeX 3137–3150, 3190–3193, 3202–3224, 3520–3569 require actual packet, return and amplitude estimates from their owners.

Existing declaration boundaries

Installation.DonorGramJets.total_gram_jets concerns one prescribed native donor family at nativeScale. Correction.Phase1.NativeMetricBridge supplies scalar fixed-slot estimates. NewBatch08.observation_metric_sums_jet_le_of_shell_counts supplies differentiated native metric components for specified Schwartz packet families. Convergence.actual_transfer_full_tensor_contraction consumes an actual comparison bound for one installed V. None of these declares the joint same-base g,F raw error, arbitrary forcing family, whole operator jet and all j<i physical crosses shown above. NewBatch09.velocity_selfGram_jetBudget already supplies any desired hvel from a grade-(J+1) position budget, with V_i=P_i/δ; no new position-to-velocity declaration is required.

## Exact boundary and checks

The same g, F, mu and finite family of increments occur in every individual error and in the total actual endpoint. The forcing family consists of genuine dependent covariant forms. Its members need not be symmetric or separately smooth: the incoming JetBudget hypothesis states exactly the required regularity of each actual compensated error on the whole true chart target. The numerical set B need only lie in that target. For B a singleton, prices may be chosen separately at each point while the same declaration still requires the stated target regularity.

Each original cross contains both ordered slots and each j<i pair is charged once. Two orderedGram applications therefore cost 2^J(2 V_j V_i). The same real scale has cost mu^2, including zero or negative mu. The width is positive with no upper-bound premise. Empty ranges, zero-dimensional models and empty observation sets retain their literal meanings; no nonempty, orientation, connectedness, compactness, orthogonality or support-separation premise is added.

A sharp order-zero boundary is the actual Euclidean identity increment repeated m times with F=0 and mu=1. Taking each T_i to be minus its own actual derivative Gram makes every single compensated error zero. The total raw error is still minus m(m-1) times that Gram. Its unit-slot size agrees with the triangular price. This prevents deleting an ordered slot or treating all interactions as free. The independent consumer should preserve actual maps and tensor slots in this test rather than only verifying an unrelated scalar polynomial.

The fixed paper is commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d, file papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex, Git blob c823daa54a9eac94ac2c2fc5926082c84ab415ab. Lines 3137–3154 retain spatial decay during mixed responses; lines 3195–3224 budget local sums and choices of small exponents. This finite exact positive price supplies no cancellation, exponent gain or actual packet construction by itself. Theorem 1 remains open.

## Validation and publication gates

Before each finite shared-lock compiler batch, the coordinator archives both exact source candidates and the runner. Actual Lake and strict Lean outputs, all failures, source/import/control hashes and every requested native axiom result remain archived. No sorry, admit, custom axiom, hidden weakening or disabled linter is permitted. The root publishes only these owned paths and supporting records from the latest main with expected_sha and force=false, then reads every immutable file back in full. Graph completion or a verified leaf is not a stopping condition.
