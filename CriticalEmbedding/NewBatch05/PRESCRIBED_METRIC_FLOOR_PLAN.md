# The restricted adjoint and its floor in two prescribed metrics

The proposed file `CriticalEmbedding/NewBatch05/PrescribedMetricFloor.lean` would export one declaration, `CriticalEmbedding.NewBatch05.exists_prescribed_metric_kernel_adjoint_floor`. This is a pre-claim plan. Its scope is a metric adapter for the existing Stress estimate. The candidate has no implementation or compiler receipt.

## Typed contract

`H` is the held row into the bundle `W`. `A` is the second row into `E`. The source `V` and residual target `E` have their given real topological vector structures and bundle atlases. Their two continuous metrics supply the inner products used for the estimate. `S`, `T` and `R` are the finite-dimensional real model spaces of `V`, `W` and `E`, respectively. The types below use the indicated namespace and openings.

```lean
open Bundle Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch05

variable {P K S T R : Type*}
  [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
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

theorem exists_prescribed_metric_kernel_adjoint_floor
    (gV : ContinuousRiemannianMetric S V) (gE : ContinuousRiemannianMetric R E)
    (H : (z : P × K) → V z →L[ℝ] W z)
    (A : (z : P × K) → V z →L[ℝ] E z) :
    ∃ D : (z : P × K) → E z →L[ℝ] (H z).ker,
      (∀ (z : P × K) (y : E z) (w : (H z).ker),
        gV.inner z (D z y : V z) (w : V z) = gE.inner z y (A z (w : V z))) ∧
      ∀ p₀ : P,
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] T)
            (E := fun t => V t →L[ℝ] W t) z (H z)) (p₀, k)) →
        (∀ k : K, ContinuousAt
          (fun z : P × K => TotalSpace.mk' (S →L[ℝ] R)
            (E := fun t => V t →L[ℝ] E t) z (A z)) (p₀, k)) →
        (∀ k : K, Function.Surjective (H (p₀, k)) ∧
          Function.Surjective ((A (p₀, k)).toLinearMap.domRestrict (H (p₀, k)).ker)) →
        ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ (k : K) (y : E (p, k)),
          κ * Real.sqrt (gE.inner (p, k) y y) ≤
            Real.sqrt (gV.inner (p, k) (D (p, k) y : V (p, k))
              (D (p, k) y : V (p, k)))

end CriticalEmbedding.NewBatch05
```

The first conjunct characterizes `D z y` uniquely inside the actual kernel. If two vectors satisfy it, their difference pairs to zero with every kernel vector, in particular with itself, and positivity of `gV` forces it to vanish. `D` precedes every center and every slice hypothesis. The second conjunct therefore measures the same vector as the pairing in the first conjunct. Continuity of the family `D` is outside this contract. The assumptions on `V` and `E` can be obtained by forgetting previously supplied norms. The held output `W` keeps its original normed spaces throughout.

## Construction and exact upstream call

The proposed single project import is `CriticalEmbedding.Stress.BundleKernelConorm`. Its `BundleKernelEstimates` dependency already imports `Mathlib.Topology.VectorBundle.Riemannian`. Its adjoint and finite-rank dependencies provide the other Mathlib interfaces below. UT16 and UT18 are verified examples of the explicit instance pattern. They add no project import to this leaf. [Original estimate](../Stress/BundleKernelConorm.lean#L31), [metric import](../Stress/BundleKernelEstimates.lean#L1), [UT16 indexed registration](HeldKernelComparison.lean#L219), [UT18 single-family registration](MetricBundleSmoothing.lean#L50)

1. For the abstract family `V`, install `RiemannianBundle V` using `⟨gV.toRiemannianMetric⟩`. For each `z`, select exactly `Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal (E := V) z` and `Bundle.instInnerProductSpaceReal (E := V) z`. Set `IsContinuousRiemannianBundle S V` to `⟨⟨gV.inner, gV.continuous, fun _ _ _ => rfl⟩⟩`. Apply the same three choices independently to `E` with `gE` and model `R`. This gives the identical input bilinear forms on evaluation in the new inner products. The construction `InnerProductSpace.Core.toNormedAddCommGroupOfTopology` explicitly preserves the given topology. `toNormedSpaceOfTopology` uses the given module operations. Thus the original continuous linear maps `H z` and `A z` keep their carriers, linear actions and continuity proofs. The kernel is the same submodule with the same subtype topology. The original `VectorBundle` instances induce the same two Hom total-space topologies in the center hypotheses. No equality of the old and new norms is used. [Bundle metric registration](../../.lake/packages/mathlib/Mathlib/Topology/VectorBundle/Riemannian.lean#L420), [preservation of the original topology](../../.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Defs.lean#L537), [Hom atlas](../../.lake/packages/mathlib/Mathlib/Topology/VectorBundle/Hom.lean#L172)

2. Set the families of finite-dimensional instances to `fun z => VectorBundle.finiteDimensional ℝ S V z` and `fun z => VectorBundle.finiteDimensional ℝ R E z`, exactly as in the published Stress statement. `FiniteDimensional.finiteDimensional_submodule` gives finite dimension of `(H z).ker`. The physical Hilbert structures on `(H z).ker` and `E z` are complete by `FiniteDimensional.complete ℝ _` if an explicit instance is required. This works at every `z` including points where `H z` loses rank. The fixed model dimensions suffice, with no choice of a global frame or rank for the kernel. [Fiber dimension](../../.lake/packages/mathlib/Mathlib/Topology/VectorBundle/FiniteDimensional.lean#L28), [submodule dimension](../../.lake/packages/mathlib/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean#L131), [finite-dimensional completeness](../../.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L28)

3. Define `D z := ((A z).comp (H z).ker.subtypeL).adjoint` with the two physical Hilbert structures. For `w : (H z).ker` and `y : E z`, apply `ContinuousLinearMap.adjoint_inner_left ((A z).comp (H z).ker.subtypeL) w y`. The induced kernel inner product is the restriction of the ambient one by `Submodule.coe_inner`. Evaluating the two installed inner products yields the literal first conjunct of the contract. [Hilbert adjoint and pairing](../../.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L121), [kernel inner product](../../.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Subspace.lean#L36)

4. Introduce `p₀ hH hA h₀` only after choosing `D` and proving the pairing. The exact application is

   ```lean
   CriticalEmbedding.Stress.exists_uniform_bundle_kernel_adjoint_floor
     (P := P) (K := K) (S := S) (T := T) (R := R)
     (V := V) (H := W) (E := E) H A p₀ hH hA h₀
   ```

   The original formal parameter named `H` denotes the held **output family** `W`. The first explicit operator argument is our held **map** `H`. Keep the resulting `κ`, its positivity proof and its neighborhood unchanged. For each `k,y`, rewrite the two physical norms in its inequality using `norm_eq_sqrt_real_inner`. The second norm is the norm of the chosen `D (p,k) y` in the actual kernel. Restriction of the inner product and evaluation of the two registered forms yield exactly the displayed square roots. [Norm identity](../../.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Basic.lean#L384)

## Boundaries and ownership

* If `P` is empty, the indexed family `D` still exists and its center conclusion is vacuous. If `K` is empty, the per-mark conclusions are vacuous and a positive constant such as `1` is possible for each center. For a zero-dimensional residual target, the pairing and the bound evaluate at its sole vector `0`. A zero kernel likewise permits the estimate whenever the stated slice surjectivity holds. No nonempty, positive-rank or global surjectivity hypothesis is required to define `D`.
* The local theorem requires compactness of `K`. For compact `P`, a later consumer may take a finite subcover of the neighborhoods while retaining this single `D`. That compact-`P` corollary is outside the proposed file. The candidate requires continuous metrics and slice continuity of `H,A` only. It does not select a comparison, an epimorphism, an extension, a polynomial approximant or an endpoint.
* The read-only inventory examined all 417 comments then returned for coordination issue 1 through `7445698006`. The original Stress window's `7423922307` records the uniform preimage and adjoint-floor results for the actual kernel. B05 `7442634641` records the separate need to register an independently prescribed metric, and `7445348458` retains the original S04a `ReferenceEpi` ownership. The inventory found no registered declaration with the combined two-metric pairing and floor stated here. A fresh coordination check is required before any registration. The original Stress estimate and its physical endpoint application retain their existing owners. [Original Stress record](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7423922307), [metric boundary](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442634641), [reference election boundary](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445348458), [TeX 1548 audit](../Stress/Phase1/Audit.md#L52)
