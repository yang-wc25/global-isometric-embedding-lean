# Recovering smooth Hom sections from their actual total-space actions

## Status and existing interfaces

This is a candidate for the root's claims review. The proposed producer would be
`CriticalEmbedding/NewBatch05/HomEvaluation.lean`, with the two declarations below.
The plan has no compiled declaration or verification receipt.

The source inventory covers the pinned Mathlib vector-bundle and calculus modules,
the globalEmbedding dependency, Phase1 and the new-batch Lean modules in the
synchronized checkout. The following existing interfaces supply the proof.

| Interface | Existing scope | Use here |
| --- | --- | --- |
| `ContMDiff.clm_bundle_apply`, Mathlib `Geometry/Manifold/VectorBundle/Hom.lean:332` | Evaluation of a smooth parametrized dependent linear map on a smooth vector | Evaluate at the tautological vector on the genuine source total space |
| `Bundle.contMDiff_proj`, Mathlib `Geometry/Manifold/VectorBundle/Basic.lean:211` | Smoothness of the projection from a charted fiber-bundle total space | Pull the given Hom section back along its source projection |
| `Phase1.contMDiffAt_bundleHom_of_frame_evaluations`, `Foundations/Phase1/BundleHomOperations.lean:33` | Finite-dimensional source model, arbitrary target model, actual vector bundles, all constant vectors in the source frame at the point | Recognize the original Hom section locally |
| `Bundle.contMDiffAt_section`, Mathlib `Geometry/Manifold/VectorBundle/Basic.lean:204` | Coordinate criterion for a section at a point in its distinguished trivialization | The inverse frame vector has locally constant source coordinate |
| `NewBatch02.sectionOfTangentEvaluation`, `NewBatch02/TangentHomSection.lean:20` | Tangent source and trivial target | Existing specialization |
| `NewBatch10.smoothBundleTrivialization`, `NewBatch10/SmoothBundleTrivialization.lean:33` | Arbitrary source and fixed trivial target, actual linear equivalences | Its proof at lines 51–60 supplies the inverse-frame argument with no smooth vector-bundle instance |
| `Phase1.contMDiffAt_inverse_frame_vector`, `Foundations/Phase1/BundleSmooth.lean:46` | Any smooth source frame when a `ContMDiffVectorBundle` is in scope | Available to smooth-bundle applications |
| `Phase1.contMDiff_bundle_inverse`, `Foundations/Phase1/StressMetric.lean:196` | Smooth inverse Hom section from a smooth family of equivalences with complete source model | Existing inversion theorem. The second proposed declaration can read both given smooth actions directly |

No declaration with the full global equivalence for two arbitrary nontrivial
bundles was found in the inspected sources. Mathlib's `contMDiffAt_hom_bundle`
compares with operator coordinates. The fixed-vector criterion in Phase1
already proves the finite-dimensional passage from evaluations to operators.

## Common typed parameters

All terms below use the original topology and charted space on each total
space, and the original Hom-bundle atlas. The following are shared parameters
for the proposed signatures, in namespace `CriticalEmbedding.NewBatch05`.

```lean
open Bundle Manifold
open scoped ContDiff

variable {X H B F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
  {I : ModelWithCorners ℝ X H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U V : B → Type*}
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul ℝ (U x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [TopologicalSpace (TotalSpace G V)] [FiberBundle G V] [VectorBundle ℝ G V]
  {k : ℕ∞ω}
```

The topological module laws are stated for both families so both actual Hom
atlases, including the reverse Hom atlas in the second declaration, use their
given structures. The finite-dimensional assumption below concerns only F.
The base model may have corners. The base can be empty and the fibers can
have dimension zero. There is no bound on dimension, compactness assumption,
prescribed metric, global frame or smooth-bundle instance in either signature.

## UT25a. One actual dependent linear family

```lean
theorem contMDiff_bundleHom_iff_totalSpace [FiniteDimensional ℝ F]
    (A : (x : B) → U x →L[ℝ] V x) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) k
      (fun x => TotalSpace.mk' (F →L[ℝ] G)
        (E := fun b => U b →L[ℝ] V b) x (A x)) ↔
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) k
      (fun z : TotalSpace F U => TotalSpace.mk' G (E := V) z.proj (A z.proj z.snd))
```

For the forward implication take the parameter manifold to be `TotalSpace F U`,
the base function to be its projection and the vector at z to be z.snd.
The projected operator is smooth by composing the supplied Hom section with
`Bundle.contMDiff_proj U`. The vector section is the identity on the actual
total space. Apply `ContMDiff.clm_bundle_apply` once. This direction uses
neither finite-dimensionality nor smooth-bundle instances on either side.

For the reverse implication fix i in B and apply the Phase1 frame-evaluation
criterion to A at i. For each v in F put t equal to `trivializationAt F U i`.
The section with value `t.symmL ℝ x v` is smooth at i: apply
`Bundle.contMDiffAt_section`, use the constant map v, and on the neighborhood
`t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F U i)` use
`t.symmL_apply` and `t.apply_mk_symm`. Compose the supplied smooth
total-space action at that frame vector with this local section. This is
exactly the input to the existing criterion. Only the reverse implication
uses finite-dimensionality of F, through that criterion. G may be infinite
dimensional; smooth transition functions are unnecessary because the local
test takes place in the distinguished frame at its own center.

## UT25b. Both Hom sections of the same specified equivalence

```lean
theorem contMDiff_bundleEquiv_of_totalSpace_diffeomorph [FiniteDimensional ℝ F]
    (S : (x : B) → U x ≃L[ℝ] V x)
    (Φ : Diffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G))
      (TotalSpace F U) (TotalSpace G V) k)
    (hf : ∀ z, Φ z = TotalSpace.mk' G (E := V) z.proj (S z.proj z.snd))
    (hi : ∀ z, Φ.symm z = TotalSpace.mk' F (E := U) z.proj ((S z.proj).symm z.snd)) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) k
      (fun x => TotalSpace.mk' (F →L[ℝ] G) (E := fun b => U b →L[ℝ] V b)
        x (S x).toContinuousLinearMap) ∧
    ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) k
      (fun x => TotalSpace.mk' (G →L[ℝ] F) (E := fun b => V b →L[ℝ] U b)
        x (S x).symm.toContinuousLinearMap)
```

Use `Φ.contMDiff.congr (fun z => (hf z).symm)` for the forward evaluation
and `Φ.symm.contMDiff.congr (fun z => (hi z).symm)` for the inverse.
Apply UT25a backwards to the forward evaluation. For the inverse conclusion,
fix its current base point x. `VectorBundle.finiteDimensional ℝ F U x`
gives finite-dimensionality of U(x), `(S x).finiteDimensional` transports
it to V(x), and
`(VectorBundle.continuousLinearEquivAt ℝ G V x).finiteDimensional`
transports it to G. Apply UT25a backwards with the two bundles exchanged,
then specialize its conclusion at x. When B is empty the pointwise goal
is vacuous. This obtains both sections for the very same S and S.symm,
uses both literal given actions, and needs no target finite-dimensional
input or choice of a base point.

## Dependencies and validation boundary

The first declaration depends only on the original frame criterion, Mathlib
projection and evaluation, and the pointwise inverse-frame calculation.
The second depends on the first and the existing chart equivalence and
finite-dimensional transport. UT25 is therefore a generic consumer of
these existing declarations. UT24 would be a later application and need
not be imported into UT25.

If the root registers the leaf, validation should compile the two real
signatures strictly, query the axioms of both and check applicability
to the same forward and inverse formulas. This planning step claims no
Lean source, verification result or manuscript theorem.
