# Theorem 1 and the scheduled endpoint on the same prescribed metric

The public target at main `4b9c42699ed2865d54b6d3bda33b28c3c757e3df` preserves the quantifiers of Theorem 1. Its scheduled endpoint establishes all four Lean conclusions for one specified series on supplied data. The unconditional proposition remains open. This review records source identities and declaration heads. No new proof or native query was produced.

## Existing coverage

Three earlier reviews already cover the dimension threshold, disconnected and nonorientable sources, one physical sequence and both height reserves:

| Existing record under CriticalEmbedding | Git blob |
|---|---|
| NewBatch10/EndpointQuantifierReview.md | `74f9b0fe329a854c9506bef1707993448a2f6e31` |
| ThirdBatch10/reviews/global-target-quantifier.md | `81f7a8ee226d346c8d5ce333b68423e23a4d8295` |
| Endpoint/AUDIT.md | `91b7c78be6be9c6bb777878c67a24fbc44f606ce` |

B10's `NewBatch10/NormalEulerComponentReview.md` (Git `4e7078b98a0f7b3deea30d86bc4f9874683042df`) covers the earlier componentwise relative orientation argument. The addition here checks the exact target, both metric arguments, the height theorem's empty-complement branch and the complete scheduled consumer against one fresh main snapshot. Paths below are under `CriticalEmbedding/` unless specified otherwise.

## Public target

The fixed manuscript is `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` (Git `c823daa54a9eac94ac2c2fc5926082c84ab415ab`). Lines 21–25 and 47–51 state the independent metric and exact Euclidean dimension; 3664–3676 and 3688–3715 establish the three geometric properties of the same limiting map; 3720 places the dimension bound before the manifold or metric and before later grade/atlas choices.

The root `CriticalEmbedding.lean` (Git `d7b2493ce2fe760d1fb1ff320162a4323aa50853`) has the single import `CriticalEmbedding.Foundations.Target`. In namespace `CriticalEmbedding`, universe `u`, the actual exported **definitions** are as follows (`Foundations/Target.lean`, Git `ed0881b479ad7be23df395174b1b3fe962363e71`, lines 19–40).

```lean
def criticalDim (n : ℕ) : ℕ := n * (n + 1) / 2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Quantified prescribed-metric statement at one dimension. -/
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

/-- Proof target: the dimension threshold precedes the choice of manifold and metric. -/
def PrescribedMetricTarget : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → PrescribedMetricAt.{u} n
```

The positive smooth metric is universally quantified after the source. Its tensor values are the inner products of this independently supplied g. The existential binds one F in dimension n(n+1)/2 for smoothness, topological embedding, differential injectivity and equality of bilinear forms in both tangent slots. This is Riemannian isometry; no inequality or equality comparing every ambient chord to the full intrinsic distance is part of the target.

The requested integer tail is expressed on ℕ, as dimensions are nonnegative. At every source universe u the existential precedes all its manifolds and metrics. To use one absolute dimension seed even across universes, first produce a closed natural-number tail. The numerical source `Endpoint/UniformThreshold.lean` (Git `3037a6df59f0cbf0ae98365dfe75be6b2d4106ab`) exports exactly `def arithmeticThreshold (C : ℕ) : ℕ := max (2 ^ 40) ((200 * (C + 128)) ^ 2)` and `theorem arithmeticOnTail (C n : ℕ) (hn : arithmeticThreshold C ≤ n) : ArithmeticOnTail n C`. Application requires one absolute geometric C covering the marked one- and two-direction losses and extra slots. An individual manifold's chart or component count, movement reserve and attained high derivative prices may influence the construction after choosing n. They cannot determine the outer n₀. The existing numerical threshold covers the tests in its own structure.

## Two distinct metric arguments and one P

The endpoint's `Reference.Draft.Metric` is definitionally the public metric type, by `Reference/InterfaceDraft.lean` (Git `f87322759b8bb5121523bdc574a8dde7fd214a33`):

```lean
abbrev Metric (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)
```

The first argument g of the scheduled theorem below enters `FixedChartResidualBounds`, and its conclusion equates the Gram to this same g. The second metric, `auxiliary`, supplies the tangent bundle metric for derivative budgets and componentwise distance. It may be instantiated with g if the upstream producers certify all of those budgets and margins for that choice. An auxiliary-distance estimate alone supplies no original-g defect.

In `Endpoint/NativeSeriesEndpoint.lean` (Git `06cef14677c2d5c757b8a0ac833d7de01b5dad2a`, lines 30–38 and 136–153) the exact residual head is:

```lean
def FixedChartResidualBounds
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : ℕ → M → V) (μ : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ x : M, ∃ e : OpenPartialHomeomorph M (E n),
    e ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ e.source ∧
    ∀ k l : Fin n, ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Convergence.chartBilinCoefficient e (Convergence.physicalDividedResidual g F μ h j)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) (e x)‖ ≤ C
```

One actual chart is fixed per x for all operations and ordered coordinate slots. The eventual bound and stage may depend on x and the slots. `Convergence/PhysicalResidualBounds.lean` (Git `7eff55c7f5992afb8a093f0bf3e90a8384e088e0`, lines 79–84) defines the divided residual as ((μ²)hⱼ)⁻¹ times `originalResidual g (Fseq j)`. The endpoint proof calls `physical_residual_limit_inputs`, rewrites its partial sums using `actualIterate_eq_partialSum` and the actual update, and invokes `smooth_repair_series_metric_limit` once. The smoothness and metric equality returned there have the same P(x)=F₀(x)+ΣⱼUⱼ(x). The projected-height convergence and injectivity proof applies to that P. The linear height readout acts on existing Euclidean coordinates; no extra target coordinate is appended.

## Empty source, component count and orientation

* `Phase1.finite_components` and `Phase1.second_countable_source` in `Foundations/Phase1/Interfaces.lean` (Git `521440384e63d2e3a293a0243aa90bd47596174c`, lines 67–79) derive both facts from the compact Euclidean-charted source. The target admits every such finite component count without a bound common to M or controlled by n₀. Infinitely many open components would violate compactness. No second-countability hypothesis needs adding.
* For `IsEmpty M` the existing zero-map witness works for each supplied g, including n=0. Its immersion and Gram conclusions are pointwise on an empty type. For a connected nonempty source, the cross-component clause quantified below is vacuous, even though the scheduled API still asks for a positive db and a strict scalar reserve. For two or more components the uniform Euclidean separation must be paid for all distinct-component pairs on the same height map.
* The source signature assumes no orientation, parallelization or globally fixed frame. Earlier Reference geometry on a nonorientable component uses the ambiently identified tangent and normal orientation systems, TeX 95–166. It remains the producers' responsibility to cover every allowed source. The endpoint's chart derivatives, inner products and distance estimates use no global orientation choice.

The exact cross-component condition is in `Reference.Draft.heightMargins`:

```lean
def heightMargins {a : ℕ} (b : M → E a) (d : M → M → ℝ) (cb db : ℝ) : Prop :=
  0 < cb ∧ 0 < db ∧
    (∀ x y, y ∈ connectedComponent x → x ≠ y → 0 < d x y) ∧
    (∀ x y, y ∈ connectedComponent x → cb * d x y ≤ ‖b x - b y‖) ∧
    (∀ x y, y ∉ connectedComponent x → db ≤ ‖b x - b y‖)
```

`Reference.heightExists_of_compact` already constructs a smooth separating height with injective differential (`Reference/HeightExistence.lean`, Git `ef5f794c157b91e98190574eacbd6f6c70e4060a`, line 149). `Reference.exists_heightMargins_of_injective_immersion` (`Reference/HeightCharts.lean`, Git `74383e6cbc319d8ccb5ccc81274b66acbae66451`, lines 271–349) uses that actual height b and an explicit auxiliary metric. Its proof forms the clopen same-component locus in M×M. For empty complement it explicitly chooses db=1 for initial margin existence. When the complement is nonempty, the norm of the difference of height values attains a positive minimum there. The extended intrinsic distance is finite for points in the same component before conversion to ℝ. The argument for different components uses Euclidean height differences and the two endpoints' cumulative position errors. For a chosen final allowance one must still ensure the two strict scalar reserve inequalities in the scheduled head. In the vacuous cross-component case db can be chosen larger if required. The actual installed projected height and its surviving reserves must be identified with those used by the later history.

## Complete scheduled consumer

`Endpoint/ScheduledNativeSeries.lean` (Git `9706e3914b57c2cdec0ab8585cd8465ed23996be`), namespace `CriticalEmbedding.Endpoint`, universes `u v`:

```lean
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

theorem scheduled_embedding_of_chart_residuals_and_budgets {S : Type v}
    (g auxiliary : Reference.Draft.Metric n M)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) (state : ℕ → S)
    (position : S → M → V) (move : ℕ → S → S → M → V)
    (hstep : ∀ j x, position (state (j + 1)) x = position (state j) x +
      move (stageIndex entry j) (state j) (state (j + 1)) x)
    (hF0 : ContMDiff IM IV ∞ (position (state 0)))
    (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hquota : Summable quota)
    (quotaAtEntry : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r)
    (hgraded : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞
        (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ A : ℝ, ∀ r, k ≤ Convergence.Checks.observedGrade (Convergence.blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r + 1)), ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k
          (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (extChartAt IM x).symm) O y‖ ≤
          A * (C (stageIndex entry j) * h j ^ (1 / 3 : ℝ))))
    (μ : ℝ) (hμ : 0 < μ)
    (hres : FixedChartResidualBounds g (fun j ↦ position (state j)) μ h)
    {a : ℕ} (project : V →L[ℝ] E a) (ρ : ℝ)
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ)
    (budgets : AmbientIncrementBudgets auxiliary
      (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) ρ derivativeCost valueCost)
    {cb db : ℝ} :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (position (state 0) x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ‖project‖ * ρ < cb → 2 * (‖project‖ * ρ) < db →
    let P := fun x ↦ position (state 0) x +
      ∑' j, move (stageIndex entry j) (state j) (state (j + 1)) x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂)
```

The scheduled section omits a separate boundarylessness binder, so that the public source hypotheses suffice for its instance context. Its additional assumptions are actual construction data. A single history supplies the update relation, block entries and recurrence, graded bounds on a common neighborhood per point, original residual, and both summable ambient movement costs. The same costs must leave positive margins for the projected installed height. No stage-independent tangential Gram bound implies the cross-component value condition. A family of candidates indexed by k does not supply the one common state/move appearing here.

The final packaging and the empty branch in `Endpoint/InterfaceChecks.lean` (Git `b18fc14f80b22a5c6dcf313902841f8f429b8166`, lines 20–60) read:

```lean
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IC" => 𝓘(ℝ, E (criticalDim n))

theorem sameMap_conclusion [CompactSpace M]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → E (criticalDim n)) (hSmooth : ContMDiff IM IC ∞ F)
    (hInjective : Function.Injective F)
    (hMetric : GlobalEmbedding.Paper.inducedMetric (I := IM) F =
      (fun x => (g.inner x).toLinearMap₁₂)) :
    ContMDiff IM IC ∞ F ∧ IsEmbedding F ∧
      (∀ x : M, Function.Injective (mfderiv IM IC F x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) F =
        (fun x => (g.inner x).toLinearMap₁₂)

omit [IsManifold IM ∞ M] in
theorem exists_witness_of_isEmpty [CompactSpace M] [IsEmpty M]
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _)) :
    ∃ F : M → E (criticalDim n),
      ContMDiff IM IC ∞ F ∧ IsEmbedding F ∧
      (∀ x : M, Function.Injective (mfderiv IM IC F x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) F =
        (fun x => (g.inner x).toLinearMap₁₂)
```

Smoothness gives continuity. Compactness with global injectivity into the Hausdorff Euclidean target gives a topological embedding. Original-g equality and g.pos applied to the difference of two tangent vectors give differential injectivity of precisely the same P (`Foundations/Phase1/Interfaces.lean`, lines 138–173).

## Remaining producers

At this main, root `dag.json` (Git `8e91636437cb07cc7a0418b9979b5af2b3388e3d`) records `frozen=false` and L05/E01/E02/E03 as `unverified`; the original owners are #9 for L05 and #10 for E01–03. `Endpoint/CONTINUATION_NEXT.md` (Git `1077ef99e31bb7f55c1d75573ee1d5d2595d432b`, lines 158–195) records the actual open interfaces.

1. E01 must connect the dimension-only inventory and geometric losses to the quantified tests (G01/P02/F05, with the later L05 construction introducing no new dimension threshold).
2. For every eligible n, nonempty M and g, the Reference/Installation work must deliver one reference after the initial allowance has been priced, realizing the initial original defect and the retained height. Existence of the standalone separating height is already available. Its retention on that installation and history is a separate obligation.
3. Q04/L01–L04 must provide one actual operation at each reachable admissible state, with its velocity, original unsmoothed transfer, graded chart bounds, movement budgets and finite block exits. `Convergence.exists_scheduled_history` (`Convergence/BlockSchedule.lean`, Git `7bfc1a74f1c1debaf5613f479224df45b0c175c9`, line 149) provides the common schedule on its stepping, forced-exit and next-entry premises. These data supply the displayed L05 consumer, enabling E02 to use the same P as witness alongside its independent empty branch.
4. E03 would expose and check an unconditional declaration of type `CriticalEmbedding.PrescribedMetricTarget.{u}`. The default entry currently exposes the proposition definition alone. The conditional endpoint closes the final implication without manufacturing the numerical tail or the geometric history.

No change to the statement, new node, or stronger topological hypothesis follows from this check.
