# The material derivative in the actual fixed and moving readings

The public Phase 1 theorems already identify the negative material derivative with each covector entry of H25 and H27 once the actual kernel section, right-null covector and metric have been identified. The moving parameter can be frozen before the public theorem is applied. A chart presented on a product requires an ordinary chain-rule rewrite in its material direction. Both operations have existing Lean proofs. This review proposes direct use at the eventual geometric call site.

The file bodies checked against the synchronized public checkout at `7170a6bf73ce` have Git blobs `4cc1b2894d95a495adfc2bb0dfd855fe1091189c` (WeightedPhysicalReading), `8ffd33470106d253cfb7f9b9bbbc8385c2cda119` (CoordinatePencil) and `c856a7ab8db0a464cb85e493490dd95a8aaccf6a` (StressPhysicalReading). The signatures below are transcribed from those sources. The application fragments document their instantiations and have not been compiled separately. [H25 formula](FixedMaterialReadings.lean) · [H27 formula and its material partial derivative](MovingMaterialReadings.lean)

## The covector entry through an actual material section

In `CriticalEmbedding.Phase1`, `X` is a real normed parameter space, and `S,V,W` are finite-dimensional real normed spaces. This theorem uses the prescribed flat metric as an explicit argument. The row target can have any of the allowed real norms. [WeightedPhysicalReading.lean](../Foundations/Phase1/WeightedPhysicalReading.lean#L90)

```lean
theorem metricRowCoefficient_mixedStress_derivative (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : X → S →L[ℝ] W) (Q : X → S) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hs : Function.Surjective (B x))
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (ξ b : StrongDual ℝ V) (hb : b ∈ (normedMixedStressPencil j (B x) ξ).ker) (k : X) :
    -ξ (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (j (Q y))) x) k) b) =
      metricRowCoefficient H (B x) (mixedStressCovector j ξ b) (fderiv ℝ B x k (Q x))
```

For H25 fix an opening parameter `z`, material mark `m`, right index `ν`, left index `h` and material direction `k = e i`. Use the actual family `Bfamily : V → S →L[ℝ] N`. Its value at `m` is `Bhat` and its derivative there is `Dshape`. The actual marked stress is the inclusion in `S` of `(InnerProductSpace.toDual ℝ Bhat.ker).symm (left z h)`. A differentiable local kernel section `qsec : V → S` through that stress determines the expression on the left. With these identifications, the entire proof of the entry identity is the following existing application followed by substitution at the mark.

```lean
metricRowCoefficient_mixedStress_derivative j Bfamily qsec hB hqsec hker hs
  Hmetric hpos (ξ z) (r z ν) hright (e i)
```

For H27, fix `p ∈ O` before taking a derivative. Set `Bp := fun x : V => B (p, x)`, `x := m p`, `angle := ξ p`, `β := r p ν`, and `H := Hmetric p`. Use a material section `qsec` through the **same** ambient stress `Q p h` at `x`. In this specialization the theorem already uses H27's literal material partial derivative.

```lean
metricRowCoefficient_mixedStress_derivative j (fun x : V => B (p, x)) qsec
  hBslice hqsec hker (hsurj p hp) (Hmetric p) (hpos p hp) (ξ p) (r p ν) hright (e i)
```

Rewriting `qsec (m p) = Q p h` converts its right side to the displayed `F p ν i h` in H27. H27 supplies pointwise positivity, surjectivity and the joint smoothness of `B` at `(p,m p)`. The derivative of the slice exists by composition with `fun x => (p,x)`. The raw H27 hypotheses permit arbitrary `Q` and `r`. The geometric application must supply membership of `Q p h` in the actual row kernel and membership of `r p ν` in the actual angular pencil's right kernel. Smoothness of `p ↦ Q p h` alone supplies no section in the variable `x`.

## The derivative of the entire coordinate pencil

In `CriticalEmbedding.Phase1.KernelAtlasChart`, take `X` and the frame space `F` real normed, `V` finite-dimensional real normed, and `S,W` finite-dimensional real inner-product spaces. The existing theorem has parameters `{B : X → S →L[ℝ] W} {i : X} (c : KernelAtlasChart B F i)`. Its left side differentiates the actual coordinate-pencil operator before evaluating its right and frame arguments. [CoordinatePencil.lean](../Foundations/Phase1/CoordinatePencil.lean#L101)

```lean
theorem coordinatePencil_derivative_reading (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (ξ b : StrongDual ℝ V) (x : X) (hx : x ∈ c.domain)
    (hB : DifferentiableAt ℝ B x) (hs : Function.Surjective (B x))
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (hb : b ∈ (coordinatePencilOperator j ξ (c.inclusion x)).ker) (k : X) (u : F) :
    -((fderiv ℝ (fun y ↦ coordinatePencilOperator j ξ (c.inclusion y)) x k) b u) =
      metricRowCoefficient H (B x) (mixedStressCovector j ξ b)
        (fderiv ℝ B x k (c.inclusion x u))
```

At a fixed mark with `q : (Bfamily m).ker` the actual Riesz stress, choose `u := (c.fiberEquiv m hx).symm q`. By `c.inclusion_eq` and `(c.fiberEquiv m hx).apply_symm_apply q`, `c.inclusion m u = (q : S)`. The same fixed `u` on the chart gives the differentiable section `fun y => c.inclusion y u`. Its local kernel equation follows from the chart domain being open and `c.inclusion_eq` at every point in it. The equality `c.coordinatePencil_ker j angle m hx` transfers intrinsic right nullity to the displayed `hb`. The direct proof term for the operator derivative is

```lean
c.coordinatePencil_derivative_reading j angle β m hx hB hs Hmetric hpos hb k u
```

For a chart over the joint family `B : P × V → S →L[ℝ] N`, specialize the same theorem at `z := (p,m p)` and in direction `((0 : P), k)`. Choose `u := (c.fiberEquiv z hz).symm ⟨Q p h, hq⟩` and use the same two chart equalities. Both derivatives can be written on the slice by the following single Mathlib application. Here `G : P × V → Y` with real normed `Y`, and `hG : DifferentiableAt ℝ G (p,x)`.

```lean
have hslice :
    fderiv ℝ (fun y : V => G (p, y)) x =
      (fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P V) :=
  (hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv
```

Evaluate `hslice` at `k` by `congrArg (fun L : V →L[ℝ] Y => L k)`. The inclusion sends `k` to `(0,k)`. Use this first with `G := B` and then, if a literal sliced operator is requested on the left, with `G := fun z => coordinatePencilOperator j (ξ p) (c.inclusion z)`. The differentiability of the latter follows from the chart's smooth inclusion at its open domain point and the outer continuous linear operator. Its angular covector is the fixed value `ξ p`. The direction and both evaluation vectors stay fixed as the material variable changes. The derivative of `fun p => B (p,m p)` would also differentiate the opening parameter and the moving mark. [Public vertical chain-rule usage](../Coefficients/Continuation/RectangularSchurNormal.lean#L103) · [Mathlib product derivative](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/FDeriv/Prod.html#hasFDerivAt_prodMk_right)

## The prescribed stress metric

In `CriticalEmbedding.Phase1`, the original manifold has a finite-dimensional real Hilbert model `E`, a model with corners `I : ModelWithCorners ℝ E H`, and is `IsManifold I ∞ M`. Write `C m` for `(stressBundleCore I M).Fiber m`. The public parameters are the given `g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)`, the mark `m : M`, and the finite-dimensional real normed row target `W`. The source installs the corresponding tangent and stress norm instances locally. [StressPhysicalReading.lean](../Foundations/Phase1/StressPhysicalReading.lean#L145)

```lean
theorem stressPhysicalCoefficient_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → C m →L[ℝ] W) (Q : X → C m) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0) (hs : Function.Surjective (B x))
    (ξ b : StrongDual ℝ (TangentSpace I m))
    (hb : b ∈ (normedMixedStressPencil (stressFiberEquiv I M m) (B x) ξ).ker) (k : X) :
    -ξ (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (stressFiberEquiv I M m (Q y))) x) k) b) =
      stressPhysicalCoefficient g m (B x) ξ b (fderiv ℝ B x k (Q x))
```

After identifying the chart with this material fiber, use `stressPhysicalCoefficient_derivative g m B qsec hB hqsec hker hs angle β hb k`. Its coefficient expands definitionally to `metricRowCoefficient (stressMetricFlat g m) (B x) (mixedStressCovector (stressFiberEquiv I M m) angle β)`. Source `stressPhysicalLift_apply` gives that coefficient by evaluating the continuous-linear lift at the same right-null covector. All metric and representation data must agree with the material chart used for H25/H27.

A further route to a material section is available on an open slice with a smooth positive metric and smooth surjective rows there. Apply `metricKernelProjection` to the fixed marked stress, using `metricKernelProjection_of_mem` at the mark, `metricKernelProjection_mem` on the neighborhood, and `contDiffOn_metricKernelProjection` for regularity. This route requires that local row data on the material slice. A supplied joint kernel chart already gives a section by its inclusion. [MetricProjection.lean](../Foundations/Phase1/MetricProjection.lean#L68) · [KernelAtlas.lean](../Foundations/Phase1/KernelAtlas.lean#L28)

## Integration decision

Directly use the frozen-parameter Phase 1 theorem for each index triple. The optional product-to-slice rewrite uses `HasFDerivAt.comp` and `hasFDerivAt_prodMk_right` for an arbitrary vector-valued map. No new public derivative theorem or production claim is needed. The outstanding geometric work supplies the actual shape and its material chart, the same right-null covectors and marked left stresses, and the corresponding prescribed metric. The section route works in the normed model of H27. Using the current `KernelAtlasChart` interface additionally requires its Hilbert models for both stress and row spaces.
