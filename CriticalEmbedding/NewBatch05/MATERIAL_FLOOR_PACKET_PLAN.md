# Independent check of the extended material row and its global floor

The ninth packet would contain two native axiom queries. The producer is `CriticalEmbedding.NewBatch05.exists_compact_prescribed_metric_kernel_adjoint_floor` (UT30). The single independent consumer would be `CriticalEmbedding.NewBatch05.ChecksMaterialFloor.original_material_extension_with_uniform_floor`, in `ChecksMaterialFloor.lean`. This plan creates no new producer, claim, or compiled reader.

## Original parameters and actual atlases

Use `I = unitInterval`, `Y = M × I`, `Z = Y × Θ`, `IM = 𝓘(ℝ,GM)`, `IT = 𝓘(ℝ,GT)` and `IZ = (IM.prod (𝓡∂ 1)).prod IT`. The smooth material projection is `pZ : ContMDiffMap IZ IM Z M ∞ := ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩`. Both uses of compactness in UT30 are for the actual factors `Y` and `Θ`. The original parameter order is retained.

* `GM` and `GT` are finite-dimensional real normed spaces. `M` and `Θ` have topologies, `ChartedSpace GM M` and `ChartedSpace GT Θ`, `IsManifold IM ∞ M` and `IsManifold IT ∞ Θ`, `T2Space` and `CompactSpace`. The hypotheses are UT26's. The fixed `θ₀ : Θ` is explicit and `M` may be empty. `Y` is compact by compactness of `M` and the closed unit interval.
* `F` is a finite-dimensional real inner product model. `V : M → Type*` has real normed fibers, its given `TopologicalSpace (TotalSpace F V)`, `FiberBundle F V`, `VectorBundle ℝ F V`, and `ContMDiffVectorBundle ∞ F V IM`. Take `g : ContMDiffRiemannianMetric IM ∞ F V`. Write `VZ = (pZ : Z → M) *ᵖ V`. Use the original topology, `FiberBundle.pullback`, `VectorBundle.pullback`, and `ContMDiffVectorBundle.pullback F V IZ pZ`. The fiber group, norm and space structure on `VZ z` come from `V (pZ z)`.
* Take `q : ℕ`, `W = EuclideanSpace ℝ (Fin q)` and `Q = EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))`. Give `H : (z : Z) → V z.1.1 →L[ℝ] W`, `ho : ∀ z, Function.Surjective (H z)` and `hH : ContMDiff IZ (IZ.prod 𝓘(ℝ,F →L[ℝ] W)) ∞ (fun z => TotalSpace.mk' (F →L[ℝ] W) (E := fun t => VZ t →L[ℝ] (Bundle.Trivial Z W) t) z (H z))`. Keep UT26's bound `hdim : Module.finrank ℝ GM + Module.finrank ℝ GT < Module.finrank ℝ F - q`.
* With the two given marks `d₀ : I`, `θ₀ : Θ`, put `L₀ m = H ((m,d₀),θ₀)`, `U = NestedRows.kernelFiber H`, `K₀ = NestedRows.kernelFiber L₀`, `KZ = (pZ : Z → M) *ᵖ K₀`. Derive `hL₀` from the first conjunct of `contMDiff_material_fixed_mark_rows (F := F) (V := V) («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH d₀ θ₀`, and `ho₀ m := ho ((m,d₀),θ₀)`. The material kernel uses both fixed marks. [Fixed-mark regularity](MaterialRowPullback.lean#L160), [UT26's actual atlas choices](OriginalMaterialKernelHom.lean#L60)
* `G` is a finite-dimensional real normed model. `E : M → Type*` has `TopologicalSpace`, `AddCommGroup`, `Module ℝ`, `IsTopologicalAddGroup` and `ContinuousSMul ℝ` on the fibers, with `TopologicalSpace (TotalSpace G E)`, `FiberBundle G E` and `VectorBundle ℝ G E`. Set `EZ = (pZ : Z → M) *ᵖ E`. Use `Pullback.TotalSpace.topologicalSpace G E (pZ : Z → M)` and the native `FiberBundle.pullback` and `VectorBundle.pullback`. Lift the topological real-module fiber structures from `E (pZ z)`. `gE : ContinuousRiemannianMetric G EZ` is on this actual pullback target. `E` may be nontrivial. Its fibers need neither an independently input norm nor a smooth vector bundle instance.

The following plans for local terms give the two existing prebundles with their physical kernel subtypes.

```lean
bZ := bundleKernelPrebundle F W IZ VZ (Bundle.Trivial Z W) H hH ho
b₀ := bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L₀ hL₀ ho₀
aZ := euclideanModelPrebundle bZ
a₀ := euclideanModelPrebundle b₀
```

Install `aZ.totalSpaceTopology`, `aZ.toFiberBundle`, `aZ.toVectorBundle` for `U`, the corresponding three from `a₀` for `K₀`, and the three canonical pullback instances along `pZ` for `KZ`. These are precisely the atlases in UT26. To supply the additional smooth instances needed when pulling back and composing Hom sections, use the following proof-local sequence on the moving kernel:

```lean
let _ := bundleKernelPrebundle_isContMDiff F W IZ VZ (Bundle.Trivial Z W) H hH ho
let _ := euclideanModelPrebundle_isContMDiff IZ bZ (k := ∞)
let _ := aZ.contMDiffVectorBundle (n := ∞) IZ
```

On the material kernel use `F W IM V (Bundle.Trivial M W) L₀ hL₀ ho₀`, `IM b₀`, and `a₀.contMDiffVectorBundle (n := ∞) IM` in the corresponding three steps. Thus both smooth bundle conditions come from the actual native prebundles. [Native smoothness](../Foundations/Phase1/BundleKernel.lean), [Euclidean atlas regularity](../Foundations/Phase1/ModelTransport.lean#L373), [verified instance pattern](SmoothHeldKernelComparison.lean#L128)

Set `gZ : ContMDiffRiemannianMetric IZ ∞ F VZ := pullbackRiemannianMetric g pZ` and fix the following projection before the quantifier on `R`:

```lean
Pker (z : Z) : VZ z →L[ℝ] (H z).ker :=
  (bundleMetricProjection gZ W H z).codRestrict (H z).ker
    (bundleMetricProjection_mem gZ W H z (ho z))
```

`Pker z` uses the actual angle and pulse at `z`. `pullbackRiemannianMetric_inner` evaluates `gZ.inner z` as `g.inner (pZ z)` on these same vectors. The physical estimate below is stated in this bilinear form. [Metric pullback and evaluation](../Foundations/Phase1/PullbackMetric.lean#L45), [prescribed projection](MetricKernelExtension.lean#L40)

## Proposed single consumer

The following notation expands only to the displayed terms. The statement introduces no public helper.

```lean
HS L := ContMDiff IZ (IZ.prod 𝓘(ℝ, Q →L[ℝ] Q)) ∞ (fun z =>
  TotalSpace.mk' (Q →L[ℝ] Q) (E := fun t => U t →L[ℝ] KZ t) z (L z))
HSi L := ContMDiff IZ (IZ.prod 𝓘(ℝ, Q →L[ℝ] Q)) ∞ (fun z =>
  TotalSpace.mk' (Q →L[ℝ] Q) (E := fun t => KZ t →L[ℝ] U t) z (L z))
HR R := ContMDiff IM (IM.prod 𝓘(ℝ, Q →L[ℝ] G)) ∞ (fun m =>
  TotalSpace.mk' (Q →L[ℝ] G) (E := fun t => K₀ t →L[ℝ] E t) m (R m))
HA A := ContMDiff IZ (IZ.prod 𝓘(ℝ, F →L[ℝ] G)) ∞ (fun z =>
  TotalSpace.mk' (F →L[ℝ] G) (E := fun t => VZ t →L[ℝ] EZ t) z (A z))
CZ := IZ.prod 𝓘(ℝ, Q)
```

After the UT26 parameters `H hH ho d₀ θ₀ g hdim` and the canonical atlas and projection lets, the result is

```lean
∃ S : (z : Z) → U z ≃L[ℝ] KZ z,
  HS (fun z => (S z).toContinuousLinearMap) ∧
  HSi (fun z => (S z).symm.toContinuousLinearMap) ∧
  ∃ Ψ : Diffeomorph CZ CZ (TotalSpace Q U) (TotalSpace Q KZ) ∞,
    (∀ u, Ψ u = TotalSpace.mk' Q (E := KZ) u.proj (S u.proj u.snd)) ∧
    (∀ v, Ψ.symm v = TotalSpace.mk' Q (E := U) v.proj ((S v.proj).symm v.snd)) ∧
    ∀ R : (m : M) → K₀ m →L[ℝ] E m,
      let T (z : Z) : U z →L[ℝ] EZ z := (R (pZ z)).comp (S z).toContinuousLinearMap
      let A (z : Z) : VZ z →L[ℝ] EZ z := (T z).comp (Pker z)
      ∀ gE : ContinuousRiemannianMetric G EZ,
        ∃ D : (z : Z) → EZ z →L[ℝ] (H z).ker,
          (∀ (z : Z) (y : EZ z) (w : (H z).ker),
            g.inner (pZ z) (D z y : VZ z) (w : VZ z) = gE.inner z y (A z (w : VZ z))) ∧
          (HR R → (∀ m, Function.Surjective (R m)) →
            HA A ∧
            (∀ (z : Z) (w : U z), A z (w : VZ z) = R (pZ z) (S z w)) ∧
            ∃ κ : ℝ, 0 < κ ∧ ∀ (z : Z) (y : EZ z),
              κ * Real.sqrt (gE.inner z y y) ≤
                Real.sqrt (g.inner (pZ z) (D z y : VZ z) (D z y : VZ z)))
```

Both `S` and `Ψ` precede every material `R`. For each `R,gE`, `A` has its displayed literal definition, and the unconditional physical pairing for `D` precedes the smoothness and surjectivity assumptions on `R`. Under those assumptions, the same `A` is smooth with exact values on the actual kernel, and the returned single `κ` works on the entire original `Z` for that same `D`.

## Existing declarations and exact applications

The intended direct imports are `CriticalEmbedding.NewBatch05.OriginalMaterialKernelHom`, `CriticalEmbedding.NewBatch05.MetricKernelExtension`, and `CriticalEmbedding.NewBatch05.CompactMetricFloor`. The first brings the fixed-mark theorem through `MaterialOrderTransport` and `MaterialKernelPullback`. The second brings `BundleMetricProjection`, `PullbackMetric`, `ModelTransport`, `KernelLift` and `BundleHomOperations`. Project import-graph inspection shows `ChecksHomAngle` is absent from the closure. This reader uses the compiled production declarations as follows:

1. Invoke `exists_original_material_kernel_hom_comparison (GM := GM) (GT := GT) (F := F) (V := V) H hH ho d₀ θ₀ g hdim` once. Obtain `S,hS,hSi,Ψ,hΨ,hΨi`. Ascribe `Ψ` to the literal original total-space diffeomorphism when opening UT26's lets, then return these same data. Introduce `R`, define its `T,A`, and introduce `gE`. [UT26](OriginalMaterialKernelHom.lean#L96)
2. Invoke `exists_compact_prescribed_metric_kernel_adjoint_floor (P := M × I) (K := Θ) (S := F) (T := W) (R := G) (V := VZ) (W := Bundle.Trivial Z W) (E := EZ) gZ.toContinuousRiemannianMetric gE H A` once. Obtain `D,hpair,hfloor` before either premise on `R`. The `.toContinuousRiemannianMetric` field has the same bilinear form. Evaluate `gZ.inner` with `pullbackRiemannianMetric_inner` to return `D` and its unconditional physical pairing. [UT30](CompactMetricFloor.lean#L32)
3. Given `hR : HR R`, use `contMDiff_pullback_bundle_row (S := Q) (F := K₀) (D := E) G R pZ hR`. Its compiled interface here takes the original normed material kernel fibers, finite model `Q`, the smooth source bundle `ContMDiffVectorBundle ∞ Q K₀ IM`, and the original topological real-module target `E` with finite normed model `G`. Its explicit parameters in order are `G R pZ hR`. Its result is `ContMDiff IZ (IZ.prod 𝓘(ℝ,Q →L[ℝ] G)) ∞ (fun z => TotalSpace.mk' (Q →L[ℝ] G) (E := fun t => KZ t →L[ℝ] EZ t) z (R (pZ z)))`. The upstream compilation confirms its source and target model finite-dimensional parameters and its source smooth-bundle parameter. It takes no target smooth-bundle instance. Here UT30 already uses finite `G`. [Original pullback theorem](../Foundations/Phase1/BundleMetricProjection.lean#L294), [compiler record of the included parameters](verification/pullback-kernel-dep-CriticalEmbedding.Foundations.Phase1.BundleMetricProjection.log#L70)
4. Apply `contMDiff_bundle_comp (S := Q) (T := Q) (U := G) (F := U) (D := KZ) (G := EZ) (fun z => (S z).toContinuousLinearMap) (fun z => R (pZ z)) hS hpR`. The first three names designate source, intermediate and target models, and the next three their actual bundle families. It uses finite dimension of the source model and `ContMDiffVectorBundle ∞ Q U IZ` along with the three original topological-vector-bundle structures. It yields the smooth native `Q →L[ℝ] G` Hom section for exactly `T`. No second UT25 argument or smoothness hypothesis on `T` is introduced. [Original composition signature](../Foundations/Phase1/BundleHomOperations.lean#L50)
5. Apply `smooth_metric_kernel_extension («I» := IZ) (F := F) (W := W) (G := G) (V := VZ) (D := Bundle.Trivial Z W) (E := EZ) gZ H hH ho` to this `T,hT`. Its atlas is `aZ`; its projection is `Pker` by construction. Obtain smoothness of `A`, `(A z).comp (H z).ker.subtypeL = T z`, the projection orthogonality and the restricted-surjectivity implication. Evaluating its operator equality using `congrArg (fun L : U z →L[ℝ] EZ z => L w)` gives the literal reading `R (pZ z) (S z w)`. The witness `fun z => (hontoR (pZ z)).comp (S z).surjective` proves `T` onto, so the same ambient `A` restricts onto the target. [UT29](MetricKernelExtension.lean#L40)
6. Finally use `hfloor hH.continuous hA.continuous (fun z => ⟨ho z,hAonto z⟩)`. Read its last square root via `pullbackRiemannianMetric_inner`. The ambient extension, the restricted adjoint and the eventual inequality are all for the same `H,A,D`. The original fiber norms remain the ones used to type the continuous linear maps. The quantitative conclusion uses the named physical metrics. An isometry of `S` or an equality with the old quotient norm is unnecessary.

## Scope and provenance

| Dependency | Source SHA-256 | Object SHA-256 |
|---|---|---|
| UT26 | `98dcdabcdfd19e82e68bc1bf053abcf3cd194750564eed396e0f0eda7badff12` | `fad46d279f54255586817a794ac9a914033ed48d370feb27b0b682bd50c1c0ea` |
| UT29 | `4e596f4a01d7fa123b241e7279ae7c514ab854af49ab52693d3f7a662084f26c` | `230dce621493b919d580600e3703ad9273eb6d17a7846b2d6d8e896d66023a5f` |
| UT30 | `6fc72d3b399e1f6431d41bb52a19b786c38bccc219cad97455239499176c7148` | `66f4fcf3cf64b5c26d9c2fa918b4491c4e0e7b688e7626d16372c072165a3321` |

The two proposed native queries cover UT30 and this single independent consumer. UT26 and UT29 are imports with their own verification receipts. Any local definition needed to expose an existing projection, atlas or pullback instance remains private to the reader. Neither the producer list nor the verification scope of earlier packets grows.

The read-only Issue 1 inventory covered 448 comments through `7446360452`. B05 `7446314325` registers UT30's compact floor. Original Stress S04a owns the material reference epimorphism and physical endpoint. This consumer quantifies over `R` and gives conditional conclusions for a smooth onto `R`; it provides neither its election nor the original geometric production of the held row `H`. B01 `7446197027` treats a central kernel chart for a mixed-stress pencil, with different operators and target. The proposed reader also leaves angular polynomial approximation and the final isometric embedding theorem open. [UT30 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446314325), [material comparison boundary](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7445348458), [B01 central chart contract](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7446197027)
