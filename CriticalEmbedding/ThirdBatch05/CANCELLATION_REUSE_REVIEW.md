# Stable cancellation of the held kernel at TeX 1537–1546

Given the actual smooth onto held-row family, a fixed pulse and angle, the prescribed smooth bundle metric, and the rank inequality, `CriticalEmbedding.NewBatch05.exists_original_material_kernel_comparison` constructs a fiberwise continuous linear equivalence from the moving kernel to the pullback of the fixed material kernel. It also gives a smooth total-space diffeomorphism in the manuscript's parameter order whose forward and inverse actions are those very same fiber maps. A caller can import `CriticalEmbedding.NewBatch05.OriginalMaterialKernelComparison` directly. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L169-L235)

The manuscript is pinned at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The target source below belongs to `22fcd03a065211a384c9747eb23875d787b5e384`, with Lean `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the parallelizable global dependency `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. This source review adds zero Lean declarations and ran zero native checks. [Paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1537-L1546) · [Toolchain](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/lean-toolchain) · [Manifest](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/lake-manifest.json)

## What the geometric caller supplies

1. Instantiate the compact Hausdorff smooth real manifolds `M` and `Θ` and the finite-dimensional smooth bundle `V` on `M` from the source contract below. In the paper these are the material manifold, the actual angle torus, and `Sym²(TM)`. The interval is a separate factor with its boundary model. Give the smooth metric `g` on `V`. With the paper's tangent metric, `Phase1.stressRiemannianMetric` already constructs this metric for the stress bundle. Use a compatible stress fiber model and its instances. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/StressGeometry.lean#L126-L136) · [Stress model instances](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/StressKernel.lean#L18-L46)
2. Form `H ((m,d),θ)` from the same ordered `q` held named rows at that pulse and actual angle, prove the joint smooth section statement `hH` in the pulled-back Hom bundle, and supply `ho` at every such mark. TeX 1481–1485 cites this epimorphism from the preceding construction. The comparison accepts it as input. The smoothness and surjectivity proofs concern this whole ordered held-row map on the full parameter base. [Paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1481-L1485) · [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L95-L114)
3. Choose `d₀ : I` and `θ₀ : Θ`. The implementation evaluates the very same `H` at this mark to obtain the material row on `M`. It transports smoothness and surjectivity to the restriction and the reordered cylinder internally. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L108-L132)
4. Supply the precise natural-number inequality `finrank ℝ GM + finrank ℝ GT < finrank ℝ F - q`. For the paper's data the left side is `n + p`, the right side is `w = 2n − 1`, and `p = ⌊n/20⌋`. These rank identifications are part of the concrete specialization. The proof treats the pulse interval by extending from a slice. It derives every stronger intermediate inequality for the individual prefix steps from this single input. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HeldKernelComparison.lean#L314-L332) · [Paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1481-L1485)

The resulting `S` is a fiberwise linear equivalence, and both total-space actions are smooth. The nonsingular single-step rotations inside the proof are isometries. The smoothed final `S` has type `≃L[ℝ]`. The further theorem `exists_original_material_kernel_hom_comparison` also exposes the forward and inverse as smooth sections of the actual Hom bundles. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L172-L186) · [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelHom.lean#L96-L136)

The smooth onto material map `W₀₀ → E` in the next sentence of TeX 1545 is a **separate input to the endpoint extension**, and its existence is independent of the cancellation theorem's hypotheses. The existing `ChecksMaterialFloor.original_material_extension_with_uniform_floor` consumes such a row, its Hom-section smoothness, surjectivity at every material point, and the indicated metric data. It builds the ambient extension through the true kernel projection and gives a positive uniform restricted adjoint bound. The present comparison supplies the kernel identification used by that consumer. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ChecksMaterialFloor.lean#L138-L180) · [Paper](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1545-L1547)

## Where the construction is proved

Names in this table are in `CriticalEmbedding.NewBatch05` unless a different namespace is given.

| Step | Existing construction and its precise role |
|---|---|
| Single-step orthogonal operator | `Installation.PulseRotation.skew` and `rotation` implement the displayed rank-one skew difference and skew-square formula. `rotation_eq_lineRotation` identifies the **entire operator** with two successive line reflections under unit norms and nonzero denominator. `rotation_sends_held` sends the first unit to the second, `rotation_image_orthogonal` gives equality of the perpendicular images, and `rotation_fixes_common_orthogonal` fixes the common perpendicular pointwise even without unit hypotheses. `rotation_contDiffAt` proves smooth operator dependence in a fixed fiber. At equal inputs the skew difference vanishes identically. [Definitions](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Installation/PulseRotation.lean#L24-L43) · [Proofs](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Installation/PulseRotation.lean#L70-L139) |
| Continuous actions and finite composition | `continuous_bundle_rotation` proves joint evaluation continuity for arbitrary topological parameters in a continuous Riemannian bundle. `finiteTransport` composes the actual two-reflection steps in order, with `finiteTransport_sends`, `finiteTransport_natural` and `finiteTransport_constant`. The direct `lineRotation_self` proof is private. The public constant-chain identity at length one recovers that case. `finiteBundleTransport` supplies continuous total-space actions in both directions. `perpendicularEquiv` restricts the same isometry to the perpendiculars. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FiniteTransport.lean#L63-L136) · [Bundle actions](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/BundleTransport.lean#L77-L178) |
| Given homotopy | On a compact base, `exists_unit_rotation_subdivision` produces one finite time mesh with positive denominators in every fiber. `exists_unit_homotopy_transport` constructs the endpoint isometry and acts as the identity over each fiber where the entire path is constant. `exists_unit_homotopy_complement_homeomorph` identifies the actual perpendicular total spaces. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/UnitSubdivision.lean#L79-L90) · [Endpoint transport](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/BundleTransport.lean#L190-L220) · [Perpendicular total spaces](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/BundleTransport.lean#L269-L282) |
| Elect the needed directions | For the dimension-based cancellation, `exists_continuous_unit_complement_transport` smooths the continuous endpoint units into their own open hemispheres and uses `exists_smooth_unit_section_avoiding_two_antipodes` to choose a common intermediate unit on the compact material–angle slice. The rank hypothesis at that step is `dim(base) + 1 < rank(fiber)`. `exists_two_chord_homotopy` realizes any elected non-antipodal triple by a normalized continuous path with prescribed ends and midpoint. The actual endpoint proof uses `exists_two_step_transport` twice and composes the resulting isometries directly. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ContinuousUnitTransport.lean#L34-L82) · [Hemisphere approximation](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HemisphereApproximation.lean#L80-L96) · [Avoidance](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/TwoLineElection.lean#L156-L202) · [Paths and direct transport](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/TwoStepBridge.lean#L52-L123) |
| Pulse interval | `exists_dimension_pulse_complement_transport` constructs the map on the initial slice and calls `exists_interval_transport_extending_slice`. The latter transports each endpoint field along the interval retraction using `exists_pullback_unit_homotopy_transport`, then composes with the initial-slice isometry. This proves simultaneous continuity of both actions and exact agreement at pulse zero. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/DimensionPulseTransport.lean#L37-L76) · [Extension](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/RelativePullbackTransport.lean#L25-L103) · [Mesh in the pullback](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/PullbackTransport.lean#L27-L73) |
| Cancel the named lines | `heldPrefixStableSplitting` splits successive kernels of the actual held rows. `exists_elected_line_cancellation` constructs units from the normalized images of the named last axis, transports them, and applies `exists_named_line_cancellation`. `exists_finite_line_cancellation` iterates over all `Fin q` indices. `exists_held_kernel_comparison` supplies the prefix splittings, the rank bounds and their initial comparison, and returns a continuous fiberwise equivalence. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HeldPrefixStableSplitting.lean#L70-L103) · [One line](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ElectedLineCancellation.lean#L174-L200) · [Finite induction](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FiniteLineCancellation.lean#L86-L139) · [Actual rows](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HeldKernelComparison.lean#L288-L337) |
| Smooth the bundle equivalence | `exists_smooth_held_kernel_comparison` calls the continuous comparison and `exists_smooth_bundle_diffeomorph_of_metric`. Its smoothing proof selects a smooth map in the positive-pairing region of the previous map. This gives fiberwise injectivity, equal ranks give surjectivity, and the inverse Hom section is smooth. It packages the same maps as a diffeomorphism. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/SmoothHeldKernelComparison.lean#L120-L147) · [Metric smoothing](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/MetricBundleSmoothing.lean#L39-L87) · [Invertibility](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/SmoothBundleIsomorphism.lean#L142-L170) |
| Return to the original rows and parameter order | `exists_fixed_material_kernel_comparison` applies smooth cancellation after restricting and reordering the original family and pulling back its fixed material kernel atlas. `exists_original_material_kernel_comparison` composes the result with `materialOrderKernelDiffeomorph`, `materialOrderAmbientDiffeomorph` and `pullbackCompositionDiffeomorph` to return to `(M × I) × Θ`. [Source](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FixedMaterialKernelComparison.lean#L187-L205) · [Reordering](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L201-L235) |

The final caller can use the selected smooth comparison immediately after instantiating the original rows, geometry and rank inequality.

The pinned Mathlib primitives are `Submodule.reflection`, `reflection_singleton_apply` and `reflection_trans_reflection`. Its separate `reflection_sub` sends two vectors of equal norm to one another by reflecting in the perpendicular to their difference. The parallelizable export uses it in `GlobalEmbedding.Continuation.actual_exists_phase_orientation` to align a Euclidean basis direction with a norm-attaining covector direction. The target's `NewBatch02.hyperplaneRotation_apply` realizes the restriction of the skew-square formula to the actual moving hyperplanes. `Installation.PolarGap.forward_polar_gap` bounds perturbations of a polar map between close subspaces. [Mathlib reflection source, Git blob `9776903b95954661569fa604a200aad4ca9b57b5`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean#L49-L160) · [Parallelizable export, Git blob `e1afa504e427352799781f6b19c9f5e42be8a1a6`](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Probes/Probes/ActualPhaseEuclideanModel.lean#L113-L125) · [Hyperplane restriction](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch02/SmoothHyperplane.lean#L25-L45) · [Polar gap](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Installation/PolarGap.lean#L66-L87)

## Verbatim Lean contract

The excerpts below preserve the declaration text and its section binders from `OriginalMaterialKernelComparison.lean`. The source namespace is `CriticalEmbedding.NewBatch05`, with `open Bundle Manifold`, `open Phase1` and scoped notation `ContDiff unitInterval`. Omitted local helper bodies implement pullback instances and derived restrictions. They introduce no caller hypotheses. [Complete source context](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean#L44-L186)

**Base spaces, bundle, models and projections.**


```lean
variable {GM GT M Θ F : Type*} [NormedAddCommGroup GM] [NormedSpace ℝ GM]
  [TopologicalSpace M] [ChartedSpace GM M]
  [NormedAddCommGroup GT] [NormedSpace ℝ GT] [TopologicalSpace Θ] [ChartedSpace GT Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : M → Type*}
  [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

local notation "A" => M × Θ
local notation "B" => (M × Θ) × I
local notation "Z" => (M × I) × Θ
local notation "IM" => 𝓘(ℝ, GM)
local notation "IT" => 𝓘(ℝ, GT)
local notation "IA" => ModelWithCorners.prod IM IT
local notation "IB" => ModelWithCorners.prod IA (𝓡∂ 1)
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) IT
```


```lean
private abbrev originalComparisonMaterialProjection : ContMDiffMap IA IM A M ∞ :=
  ⟨Prod.fst, contMDiff_fst⟩

private abbrev originalComparisonPulseProjection : ContMDiffMap IB IA B A ∞ := ⟨Prod.fst, contMDiff_fst⟩

private abbrev originalComparisonProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩

local notation "p" => originalComparisonMaterialProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "s" => originalComparisonPulseProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "pZ" => originalComparisonProjection (GM := GM) (GT := GT) (M := M) (Θ := Θ)
local notation "VZ" => (pZ : Z → M) *ᵖ V
local notation "VA" => (p : A → M) *ᵖ V
local notation "VB" => (s : B → A) *ᵖ VA
```

**Rows, reference mark and exact smoothness predicate.**


```lean
variable {q : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin q)
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
local notation "FW" => F →L[ℝ] W
local notation "HZ" => fun z => VZ z →L[ℝ] (Bundle.Trivial Z W) z
local notation "HA" => fun a => VA a →L[ℝ] (Bundle.Trivial A W) a
local notation "HB" => fun b => VB b →L[ℝ] (Bundle.Trivial B W) b
local notation "HM" => fun m => V m →L[ℝ] (Bundle.Trivial M W) m

private abbrev originalComparisonRowSmooth (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := HZ) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : originalComparisonRowSmooth (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)

private abbrev originalComparisonBaseRow (m : M) : V m →L[ℝ] W := H ((m, d₀), θ₀)
private abbrev originalComparisonReferenceRow (a : A) : VA a →L[ℝ] W := H ((a.1, d₀), θ₀)
private abbrev originalComparisonMovingRow (b : B) : VB b →L[ℝ] W := H ((b.1.1, b.2), b.1.2)

local notation "L₀" => originalComparisonBaseRow H d₀ θ₀
local notation "R" => originalComparisonReferenceRow (GM := GM) (GT := GT) H d₀ θ₀
local notation "Hm" => originalComparisonMovingRow (GM := GM) (GT := GT) H
```

**Derived restrictions, remaining type classes and kernel atlases.** The local symbol `hr` refers to the internally proved restriction smoothness theorem, and `honto` specializes the supplied surjectivity.


```lean
local notation "hr" => originalComparisonMaterialRows_smooth (GM := GM) (GT := GT) (F := F) H hH d₀ θ₀
local notation "honto" => material_fixed_mark_rows_surjective (V := V) («W» := W) (fun z => H z) ho d₀ θ₀

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)]
```


```lean
variable [FiniteDimensional ℝ GM] [IsManifold 𝓘(ℝ, GM) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ GT] [IsManifold 𝓘(ℝ, GT) ∞ Θ] [T2Space Θ] [CompactSpace Θ]
  [FiniteDimensional ℝ F]
```


```lean
local notation "AM" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IB VB (Bundle.Trivial B W) Hm (And.right (And.right hr)) (And.right (And.right honto)))
local notation "A₀" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀ (And.left hr) (And.left honto))
local notation "AR" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IA VA (Bundle.Trivial A W) R (And.left (And.right hr)) (And.left (And.right honto)))
local notation "U" => NestedRows.kernelFiber Hm
local notation "K₀" => NestedRows.kernelFiber L₀
local notation "Kf" => (ContMDiffMap.comp p s : B → M) *ᵖ K₀
local notation "Kt" => (s : B → A) *ᵖ ((p : A → M) *ᵖ K₀)


local notation "AZ" => euclideanModelPrebundle
  (bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)
local notation "UZ" => NestedRows.kernelFiber H
local notation "KZ" => (pZ : Z → M) *ᵖ K₀
```

**Public theorem, with its final explicit arguments and complete output.**


```lean
theorem exists_original_material_kernel_comparison
    (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    let originalAtlas := AZ
    let materialAtlas := A₀
    letI : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
    letI : FiberBundle Q UZ := originalAtlas.toFiberBundle
    letI : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
    letI : FiberBundle Q K₀ := materialAtlas.toFiberBundle
    ∃ S : (z : Z) → UZ z ≃L[ℝ] K₀ z.1.1,
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (TotalSpace Q UZ) (TotalSpace Q KZ) ∞,
        (∀ z, Ψ z = TotalSpace.mk' Q (E := KZ) z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' Q (E := UZ) z.proj ((S z.proj).symm z.snd) := by
```

## Immutable source identities

Each entry is the Git blob SHA-1 over the local source bytes, checked for equality with the non-truncated pinned target tree. The table covers the final declaration and the cited construction files. The manuscript has its separate repository and blob above.

| File | Git blob |
|---|---|
| [Installation/PulseRotation.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Installation/PulseRotation.lean) | `06960f75d3ec5a9b066a0bdc1aea4062e27f96d9` |
| [NewBatch05/FiniteTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FiniteTransport.lean) | `33317e6562cbce7f4c7d639abba7cc900018ba0f` |
| [NewBatch05/BundleTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/BundleTransport.lean) | `db20df203ec06990308909fda3365ac59cd4fec5` |
| [NewBatch05/UnitSubdivision.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/UnitSubdivision.lean) | `5e1ae0968c49d10f59c88f4809b09279cb9066ff` |
| [NewBatch05/ContinuousUnitTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ContinuousUnitTransport.lean) | `76e322c86b005e9bfed06d01545afd12ef1f07b9` |
| [NewBatch05/HemisphereApproximation.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HemisphereApproximation.lean) | `3be137abb09c67c737819b630628a77b58025fcb` |
| [NewBatch05/TwoLineElection.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/TwoLineElection.lean) | `851c5e7eb3eca03f9fec7cd6e7d55179f4d05e84` |
| [NewBatch05/TwoStepBridge.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/TwoStepBridge.lean) | `40fa64e199f34865eb401f47792ead0420356a11` |
| [NewBatch05/DimensionPulseTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/DimensionPulseTransport.lean) | `41e5c9fe1341883968472db5169ec401cc7f7ce0` |
| [NewBatch05/RelativePullbackTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/RelativePullbackTransport.lean) | `fd0966a8bfaf1851c55d13eaf16935ee17e2fee9` |
| [NewBatch05/PullbackTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/PullbackTransport.lean) | `54410d1843a82b1d1ad722a6f2260430f4be03af` |
| [NewBatch05/HeldPrefixStableSplitting.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HeldPrefixStableSplitting.lean) | `b6aa49631b87ff91e26f09f5910ef72bcf00ff36` |
| [NewBatch05/ElectedLineCancellation.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ElectedLineCancellation.lean) | `9d4cf02d7701f434a1e45d98f5ac889d40c3db41` |
| [NewBatch05/NamedLineCancellation.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/NamedLineCancellation.lean) | `ca470738c8a6180ecaa7e4ed6cb5e333f81ca214` |
| [NewBatch05/FiniteLineCancellation.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FiniteLineCancellation.lean) | `e20c528a6af821064b81daf54bceef5f7fb9a9b9` |
| [NewBatch05/HeldKernelComparison.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/HeldKernelComparison.lean) | `c35a7bedc40144b0f879f0bc6e7b8945bcb33faf` |
| [NewBatch05/MetricBundleSmoothing.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/MetricBundleSmoothing.lean) | `caaecd87a5e53bcab5bf841cd9fe33395aeac78e` |
| [NewBatch05/SmoothBundleIsomorphism.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/SmoothBundleIsomorphism.lean) | `8b417e4f9edb2ec45e20c4f393e15af6f772c687` |
| [NewBatch05/SmoothHeldKernelComparison.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/SmoothHeldKernelComparison.lean) | `a933c5384e3865cce80515d9e95ff601c45ed7c0` |
| [NewBatch05/FixedMaterialKernelComparison.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/FixedMaterialKernelComparison.lean) | `e2aeba8b9d0f6a94ef9c17fa2bc9ca556398c225` |
| [NewBatch05/MaterialOrderTransport.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/MaterialOrderTransport.lean) | `bf03169260d4af6dbcdb47cf99ffacbebb1a17d5` |
| [NewBatch05/OriginalMaterialKernelComparison.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelComparison.lean) | `764da15f82cdae9b69de45999641655178e24dc0` |
| [NewBatch05/OriginalMaterialKernelHom.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/OriginalMaterialKernelHom.lean) | `2345f7e60161ca817c8dff52b19105b1da288f0d` |
| [NewBatch05/ChecksMaterialFloor.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch05/ChecksMaterialFloor.lean) | `84d24f6f8254a671e1dd72f79952886dbe1c297b` |
| [Foundations/Phase1/StressGeometry.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/StressGeometry.lean) | `d2c47cc804b6688f8d80b9d0b84da35eb8d77dab` |
| [Foundations/Phase1/StressKernel.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Foundations/Phase1/StressKernel.lean) | `464b42f5ae32fcbc6e7cb57d27869a17d23b160c` |
| [Installation/PolarGap.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/Installation/PolarGap.lean) | `41f2790b0ca29b911a327ff2cbd2c7383fa0ce4c` |
| [NewBatch02/SmoothHyperplane.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/22fcd03a065211a384c9747eb23875d787b5e384/CriticalEmbedding/NewBatch02/SmoothHyperplane.lean) | `c2268275d1b85d1b8ee6b0c6b8e92ddef89d9749` |
