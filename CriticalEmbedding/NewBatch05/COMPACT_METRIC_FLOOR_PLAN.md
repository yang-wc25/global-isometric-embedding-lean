# One prescribed-metric adjoint floor on the compact parameter product

This pre-claim plan proposes one declaration in `CriticalEmbedding/NewBatch05/CompactMetricFloor.lean`, named `CriticalEmbedding.NewBatch05.exists_compact_prescribed_metric_kernel_adjoint_floor`. The source does not yet exist. The intended direct project dependency is the frozen `NewBatch05.PrescribedMetricFloor`. Its verified producer source has SHA-256 `4dac8743af7a9c2255874ef74a8586781745cc4293885534129a8aed25e7be79`. The present plan carries no implementation or verification receipt.

## Complete proposed contract

The two compact spaces are the parameter space `P` and the mark space `K`. The bundle families live over their original product. `V` and `E` keep the given topological real-module structures and the two independently supplied metrics. `W` is the held-output bundle with its original normed fibers. The global regularity and surjectivity assumptions are implications **after** selecting `D` and stating its everywhere pairing. The definition of this adjoint therefore also applies to rows for which those implications have false premises.

```lean
open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

variable {P K S T R : Type*}
  [TopologicalSpace P] [CompactSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  {V W E : P × K → Type*}
  [∀ z, TopologicalSpace (V z)] [∀ z, AddCommGroup (V z)]
  [∀ z, Module ℝ (V z)] [∀ z, IsTopologicalAddGroup (V z)]
  [∀ z, ContinuousSMul ℝ (V z)]
  [∀ z, NormedAddCommGroup (W z)] [∀ z, NormedSpace ℝ (W z)]
  [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
  [∀ z, Module ℝ (E z)] [∀ z, IsTopologicalAddGroup (E z)]
  [∀ z, ContinuousSMul ℝ (E z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T W)] [FiberBundle T W] [VectorBundle ℝ T W]
  [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]

theorem exists_compact_prescribed_metric_kernel_adjoint_floor
    (gV : ContinuousRiemannianMetric S V) (gE : ContinuousRiemannianMetric R E)
    (H : (z : P × K) → V z →L[ℝ] W z)
    (A : (z : P × K) → V z →L[ℝ] E z) :
    ∃ D : (z : P × K) → E z →L[ℝ] (H z).ker,
      (∀ (z : P × K) (y : E z) (w : (H z).ker),
        gV.inner z (D z y : V z) (w : V z) = gE.inner z y (A z (w : V z))) ∧
      (Continuous (fun z : P × K => TotalSpace.mk' (S →L[ℝ] T)
          (E := fun t => V t →L[ℝ] W t) z (H z)) →
        Continuous (fun z : P × K => TotalSpace.mk' (S →L[ℝ] R)
          (E := fun t => V t →L[ℝ] E t) z (A z)) →
        (∀ z : P × K, Function.Surjective (H z) ∧
          Function.Surjective ((A z).toLinearMap.domRestrict (H z).ker)) →
        ∃ κ : ℝ, 0 < κ ∧ ∀ (z : P × K) (y : E z),
          κ * Real.sqrt (gE.inner z y y) ≤
            Real.sqrt (gV.inner z (D z y : V z) (D z y : V z)))

end CriticalEmbedding.NewBatch05
```

The parentheses make the entire implication chain the right operand of the conjunction. The first conjunct is available before introducing either continuity hypothesis or the rank hypotheses.

## Proof with a single choice of adjoint

1. Before introducing any global premise, obtain `⟨D, hpair, hcenters⟩` once from `exists_prescribed_metric_kernel_adjoint_floor gV gE H A`. Return that `D` and `hpair`. In the second conjunct introduce `hH hA honto`. At each `p₀ : P`, specialize `hcenters p₀ (fun k => hH.continuousAt) (fun k => hA.continuousAt) (fun k => honto (p₀,k))`. The two continuity statements concern the same total spaces as the global hypotheses. This gives a strictly positive constant on a neighborhood of `p₀` for all `k` and `y` at once. All centers use the already bound `D`. [UT28](PrescribedMetricFloor.lean#L32)

2. With `D` fixed, introduce two proof-local predicates.

   ```lean
   let Good (c : ℝ) (p : P) : Prop := ∀ (k : K) (y : E (p,k)),
     c * Real.sqrt (gE.inner (p,k) y y) ≤
       Real.sqrt (gV.inner (p,k) (D (p,k) y : V (p,k))
         (D (p,k) y : V (p,k)))
   let HasFloor (s : Set P) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ p ∈ s, Good c p
   ```

   For `s = (Set.univ : Set P)`, apply `(isCompact_univ : IsCompact (Set.univ : Set P)).induction_on (p := HasFloor)`. The pinned signature takes, in order, `HasFloor ∅`, stability under restriction, stability under binary union, and `∀ p₀ ∈ Set.univ, ∃ u ∈ 𝓝[Set.univ] p₀, HasFloor u`. It returns `HasFloor Set.univ`. [Mathlib compact-set induction](../../.lake/packages/mathlib/Mathlib/Topology/Compactness/Compact.lean#L77)

   | Required argument | Construction |
   |---|---|
   | Empty set | Take `c = 1` and `zero_lt_one`. Membership `p ∈ (∅ : Set P)` eliminates the remaining goal. |
   | Restriction from `t` to `s ⊆ t` | Keep the given constant for `t` and apply its bound to `hst hp` for `hp : p ∈ s`. |
   | Binary union | From constants `a,b` and `ha : 0 < a`, `hb : 0 < b`, take `min a b` and `lt_min ha hb`. Split `p ∈ s ∪ t`. In the left case apply `mul_le_mul_of_nonneg_right (min_le_left a b) (Real.sqrt_nonneg _)` and the bound for `s`. In the right case use `min_le_right a b` and the bound for `t`. The vector on the right is the same `D (p,k) y` in both cases. |
   | Neighborhood of each `p₀` | The UT28 specialization supplies `⟨c,hc,hnear⟩` with `hnear : ∀ᶠ p in 𝓝 p₀, Good c p`. Take `u = {p : P | Good c p}`. Its membership in `𝓝[Set.univ] p₀` follows from `hnear` and `nhdsWithin_univ`. `⟨c,hc,fun _ hp => hp⟩` proves `HasFloor u`. |

3. Unpack `HasFloor Set.univ` as `⟨κ,hκ,hall⟩`. For any `z = (p,k)` and `y : E (p,k)`, apply `hall p (Set.mem_univ p) k y`. This yields the stated global inequality in the two original bilinear forms. There is no second choice of an adjoint or separate continuity argument for a smallest singular value.

## Reuse, edge cases and ownership

* The original `Stress.exists_uniform_bundle_kernel_adjoint_floor` provides a neighborhood estimate in installed inner products at one center. UT28 supplies the same restricted adjoint across centers and reads that estimate in the two independent input metrics. Both roles are already implemented. `Stress.Phase1.compactPositiveFloor` takes a continuous positive scalar function. The candidate instead uses the neighborhood constants produced by UT28. `Coefficients.Continuation.compactMaskedKernelFloor` concerns Gram readings for fixed named masks on a compact set. `Phase1.compact_surjective_row_transpose_lower_bound` concerns rows between fixed model spaces. These conclusions have different operands from the candidate's two actual metric bundles and its restricted adjoint. [Stress estimate](../Stress/BundleKernelConorm.lean#L31), [scalar positivity](../Stress/Phase1/TopologyChecks.lean#L54), [masked Gram floor](../Coefficients/Continuation/MaskedKernelFloor.lean#L43), [fixed-space transpose](../Foundations/Phase1/KernelUniform.lean#L31)
* Compactness of `P` enters only at compact-set induction. The existing UT28 neighborhood estimates use compactness of `K`. The proof allows empty `P` or empty `K`, a zero residual target and a zero kernel whenever the displayed surjectivity premise holds. It uses no separation axiom, frame, kernel atlas, kernel-rank bound, prescribed choice of parameter center, or continuity of the field `D`. The adjoint pairing is unconditional and makes sense also at points where the held row loses rank.
* The source inventory covered the synchronized project at `eee0302663d4934380f7cd3889fb1510be69f28b`, its original and new-batch modules, the pinned globalEmbedding sources and Mathlib's compactness interfaces. The read-only Issue 1 search covered 442 comments through `7446235738`. The original Stress `7423922307` owns the moving-kernel preimage and adjoint estimates. B05 `7445959117` registers UT28 at one center, and `7446104081` registers UT29's ambient extension. No registration with this global same-`D` statement was identified. Its proposed proof consumes UT28 without changing the recorded producer or its receipts. Original S04a retains the reference epimorphism and its physical endpoint application. A fresh coordinator review precedes any claim. [Stress ownership](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7423922307), [UT28](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445959117), [UT29](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446104081)
