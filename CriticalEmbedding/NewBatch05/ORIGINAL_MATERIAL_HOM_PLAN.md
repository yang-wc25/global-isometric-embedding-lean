# UT26 original material Hom sections

The proposed file is `CriticalEmbedding/NewBatch05/OriginalMaterialKernelHom.lean`.
Its single public declaration is `exists_original_material_kernel_hom_comparison`
in `CriticalEmbedding.NewBatch05`. This is a candidate for the coordinator's claims
review. Only this plan exists at this stage.

## Dependencies and selection

| Checked interface | Use in UT26 |
| --- | --- |
| UT24, `CriticalEmbedding.NewBatch05.exists_original_material_kernel_comparison` in `OriginalMaterialKernelComparison.lean` | Select once on the original marked base. Retain that family, that diffeomorphism and its two evaluation formulas. |
| UT25, `CriticalEmbedding.NewBatch05.contMDiff_bundleEquiv_of_totalSpace_diffeomorph` in `HomEvaluation.lean` | Apply once to the four UT24 witnesses. Its two conclusions are smooth sections of the actual forward and reverse Hom bundles. |
| UT17, `contMDiff_material_fixed_mark_rows` | Its first conclusion supplies smoothness of the fixed material row on M for the original kernel prebundle. Surjectivity at that material point follows from `ho ((m,d₀),θ₀)`. |
| Phase1, `bundleKernelPrebundle`, `euclideanModelPrebundle`; Mathlib `FiberBundle.pullback`, `VectorBundle.pullback` | Install the two already constructed Euclidean-model kernel prebundles and the actual pullback of the material kernel, with their original topologies. |

The production module needs the two direct imports `OriginalMaterialKernelComparison`
and `HomEvaluation`. Their checked source SHA-256 values are respectively
`5525b0b4e56625adbc1767d3855777edd27eee1e105aa906eb11f98c0eeaada5`
and `7ccccc7c9c1d126947a71a937d305e6e2a67317789ab83a7e5e334bee39768bf`.
UT17 and the existing atlas constructors are transitive dependencies. All occurrences
of `S` below refer to the witness obtained from this one UT24 call.

## Parameters and original atlases

Use the existing closed unit interval `I` with its actual half-space smooth
structure. The following are the typed parameters, in Lean notation.

```lean
open Bundle Manifold
open scoped ContDiff unitInterval

variable {GM GT M Θ F : Type*}
  [NormedAddCommGroup GM] [NormedSpace ℝ GM] [FiniteDimensional ℝ GM]
  [TopologicalSpace M] [ChartedSpace GM M] [IsManifold 𝓘(ℝ, GM) ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup GT] [NormedSpace ℝ GT] [FiniteDimensional ℝ GT]
  [TopologicalSpace Θ] [ChartedSpace GT Θ] [IsManifold 𝓘(ℝ, GT) ∞ Θ]
  [T2Space Θ] [CompactSpace Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, GM)] {q : ℕ}
```

The abbreviations below specify both the parameter order and the topology
in each occurrence of `TotalSpace`.

- `Z := (M × I) × Θ`, `IM := 𝓘(ℝ, GM)`,
  `IZ := (IM.prod (𝓡∂ 1)).prod 𝓘(ℝ, GT)`.
  The actual smooth map `pZ : ContMDiffMap IZ IM Z M ∞` sends `z` to
  `z.1.1`, with smoothness from two first projections.
- `W := EuclideanSpace ℝ (Fin q)`,
  `Q := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))`,
  `FW := F →L[ℝ] W`, `QQ := Q →L[ℝ] Q`.
- `VZ := (pZ : Z → M) *ᵖ V`, with its pullback fiber bundle, vector bundle
  and smooth bundle and the inherited norms on the actual fibers.
  `H : (z : Z) → V z.1.1 →L[ℝ] W` is the original row. Its actual
  Hom regularity in the following signature is
  `hH : ContMDiff IZ (IZ.prod 𝓘(ℝ, FW)) ∞ (fun z => TotalSpace.mk' FW (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))`.
- `ho : ∀ z, Function.Surjective (H z)`, `d₀ : I`, `θ₀ : Θ`,
  `g : ContMDiffRiemannianMetric IM ∞ F V`, and
  `hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q`.
  The independent positive metric is UT24's input; the kernel fibers retain
  their original norms.
- Define `L₀ (m : M) : V m →L[ℝ] W := H ((m,d₀),θ₀)`. Obtain
  `h₀ : ContMDiff IM (IM.prod 𝓘(ℝ, FW)) ∞ (fun m => TotalSpace.mk' FW (E := fun t => V t →L[ℝ] (Bundle.Trivial M W) t) m (L₀ m))`
  from UT17 as above, and `ho₀ : ∀ m, Function.Surjective (L₀ m)` from `ho`.
  Both are derived before forming the native prebundle.
- `UZ := Phase1.NestedRows.kernelFiber H`, `K₀ := Phase1.NestedRows.kernelFiber L₀`,
  and `KZ := (pZ : Z → M) *ᵖ K₀`.
  `AZ := Phase1.euclideanModelPrebundle (Phase1.bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho)` and
  `A₀ := Phase1.euclideanModelPrebundle (Phase1.bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀ h₀ ho₀)`.

For the typed signature, use local abbreviations or notation for these expressions
at their displayed types. The implementation can use a typed abbreviation for
`hH`'s proposition, as in UT24. On `KZ z` use the normed group and normed
space of `K₀ (pZ z)` by `inferInstanceAs`; the inherited topology and topological
module laws are those required for the Hom atlases. The pullback total topology
below is Mathlib's topology induced by the projection and lift.

## Single public output

The input order is `H hH ho d₀ θ₀ g hdim`. A typed private abbreviation for
the original regularity predicate makes the free parameters explicit in the
section-variable declaration.

```lean
private abbrev materialHomRowRegular (H : (z : Z) → V z.1.1 →L[ℝ] W) : Prop :=
  ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FW)) ∞
    (fun z => TotalSpace.mk' FW (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))

variable (H : (z : (M × I) × Θ) → V z.1.1 →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : materialHomRowRegular (GM := GM) (GT := GT) (F := F) (V := V) H)
  (ho : ∀ z, Function.Surjective (H z)) (d₀ : I) (θ₀ : Θ)
```

The declaration with these variables and the displayed atlas abbreviations is

```lean
theorem exists_original_material_kernel_hom_comparison
    (g : ContMDiffRiemannianMetric IM ∞ F V)
    (hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q) :
    let originalAtlas := AZ
    let materialAtlas := A₀
    letI : TopologicalSpace (TotalSpace Q UZ) := originalAtlas.totalSpaceTopology
    letI : FiberBundle Q UZ := originalAtlas.toFiberBundle
    letI : VectorBundle ℝ Q UZ := originalAtlas.toVectorBundle
    letI : TopologicalSpace (TotalSpace Q K₀) := materialAtlas.totalSpaceTopology
    letI : FiberBundle Q K₀ := materialAtlas.toFiberBundle
    letI : VectorBundle ℝ Q K₀ := materialAtlas.toVectorBundle
    letI : TopologicalSpace (TotalSpace Q KZ) :=
      Pullback.TotalSpace.topologicalSpace Q K₀ (pZ : Z → M)
    letI : FiberBundle Q KZ := FiberBundle.pullback (B' := Z) (F := Q) (E := K₀) pZ
    letI : VectorBundle ℝ Q KZ :=
      VectorBundle.pullback (B' := Z) (𝕜 := ℝ) (F := Q) (E := K₀) pZ
    ∃ S : (z : Z) → UZ z ≃L[ℝ] KZ z,
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => UZ t →L[ℝ] KZ t)
          z (S z).toContinuousLinearMap) ∧
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, QQ)) ∞
        (fun z => TotalSpace.mk' QQ (E := fun t => KZ t →L[ℝ] UZ t)
          z (S z).symm.toContinuousLinearMap) ∧
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IZ 𝓘(ℝ, Q)) (ModelWithCorners.prod IZ 𝓘(ℝ, Q))
          (TotalSpace Q UZ) (TotalSpace Q KZ) ∞,
        (∀ z, Ψ z = TotalSpace.mk' Q (E := KZ) z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' Q (E := UZ) z.proj ((S z.proj).symm z.snd)
```

Obtain `⟨S, Ψ, hf, hi⟩` from UT24. Type-ascribe the same `Ψ` at the displayed
literal source and pullback target if necessary. Apply
`contMDiff_bundleEquiv_of_totalSpace_diffeomorph («I» := IZ) (F := Q) (G := Q) (U := UZ) (V := KZ) S Ψ hf hi`.
The finite-dimensional source model is the displayed Euclidean space Q.
Return the two resulting Hom sections together with that same `Ψ, hf, hi`.
Only the original Z and material M are required in this consumer.
The rank inequality is uniform through q = 0 and permits an empty M.
The chosen angle is the supplied θ₀, and connectedness and orientation
do not enter the statement.

The future verification scope is one strict source check and one independent import
with a signature and axiom query for this single declaration. Preserve every actual
attempt and its exact candidate source. The original geometric production of the
smooth onto row, the manuscript's angular model and the final embedding remain
separate incoming obligations.
