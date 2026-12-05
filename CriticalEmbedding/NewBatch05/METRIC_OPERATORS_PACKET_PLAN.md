# Two independent tests for the prescribed metric operators

This plan fixes the complete observable contracts before implementation of an independent reader. UT28 has a successful strict producer run. UT29 is registered and has source under review. Each producer must have a successful whole-source run and an identifiable imported object before the reader can be checked. The seventh packet retains its existing ten queries.

## Count and dependency graph

| Node | Public declaration in `CriticalEmbedding.NewBatch05` | Consumer |
|---|---|---|
| UT28, `PrescribedMetricFloor` | `exists_prescribed_metric_kernel_adjoint_floor` | `ChecksMetricOperators.same_fiber_two_metric_adjoint_floor` |
| UT29, `MetricKernelExtension` | `smooth_metric_kernel_extension` | `ChecksMetricOperators.nondiagonal_metric_kernel_extension` |

These four names form the planned complete native axiom query set. The independent reader will import the two production files. Every auxiliary map, bound, coordinate evaluation, smoothness fact and metric used below is private. Neither public consumer takes hypotheses. The constructs denoted by the private names in the two heads are specified below. The heads are planned Lean source signatures.

## A scalar adjoint for two different metrics on the same fiber

Use `P = K = PUnit`, `Z₁ = PUnit × PUnit` and `ZeroModel = EuclideanSpace ℝ (Fin 0)`. Set both the source and residual target to precisely `Line = Bundle.Trivial Z₁ ℝ`. The held target is `ZeroBundle = Bundle.Trivial Z₁ ZeroModel`. Use the ordinary topologies, module structures, total spaces and trivial vector-bundle instances. The two scalar metrics are distinct terms on that same `Line` family. Their private construction does not replace the ordinary norm of the public scalar coordinate.

| Private name | Definition |
|---|---|
| `lineHeld` | `(z : Z₁) → Line z →L[ℝ] ZeroBundle z`, constantly the zero operator |
| `lineRow` | `(z : Z₁) → Line z →L[ℝ] Line z`, constantly `ContinuousLinearMap.id ℝ ℝ` |
| `lineMetric4` | `ContinuousRiemannianMetric ℝ Line`, with constant bilinear section `(4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ` |
| `lineMetric9` | `ContinuousRiemannianMetric ℝ Line`, with constant bilinear section `(9 : ℝ) • ContinuousLinearMap.mul ℝ ℝ` |

For either scalar coefficient $c$, evaluation is $cxy$. Multiplicative commutativity gives symmetry, and $x\ne0$ gives $cx^2>0$. Since $c\ge1$, the open unit sublevel lies in the ordinary closed scalar unit ball. This supplies the original topology's `isVonNBounded` field through `NormedSpace.isVonNBounded_iff' ℝ`. Continuity of the actual bilinear Hom section and both required row sections follows from their subsingleton domain. No row smoothness, surjectivity, adjoint formula or norm comparison is supplied by the caller.

```lean
theorem same_fiber_two_metric_adjoint_floor :
    ∃ D : (z : Z₁) → Line z →L[ℝ] (lineHeld z).ker,
      (∀ (z : Z₁) (y : Line z), (D z y : ℝ) = (9 / 4 : ℝ) * y) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ 3 / 2 ∧
        ∀ (z : Z₁) (y : Line z),
          κ * Real.sqrt (lineMetric9.inner z y y) ≤
            Real.sqrt (lineMetric4.inner z (D z y : ℝ) (D z y : ℝ))
```

1. Apply UT28 once, with `V := Line` and `E := Line` and metrics in the displayed order. This yields one dependent `D` followed by its pairing law and its floor at each valid center.
2. Put $w=1$ in the actual held kernel. The pairing gives $4D_z(y)=9y$ for every $z,y$. No explicit inverse metric, competing adjoint or independent choice of $D$ enters the argument.
3. At the unique center, every held row is onto its zero-dimensional target and its kernel contains every scalar. The restricted identity is onto. Apply the producer's neighborhood conclusion to obtain its positive $\kappa$. Evaluate the eventual statement at its center, then use uniqueness of the material and mark points for the public universal bound.
4. Substitute $y=1$ in that same $\kappa$ bound. Its two square roots are $3$ and $9/2$, whence $\kappa\le3/2$. In particular the public $\kappa$ is supplied by UT28's actual uniform estimate. The scalar ratio is sharp, while the producer's witness need only obey the stated upper bound.

## A nondiagonal metric on an actual Euclidean plane

Use `B₂ = EuclideanSpace ℝ (Fin 0)` as both base and identity-model space, with its ordinary topology and self chart. It is inhabited and subsingleton. Use `F₂ = EuclideanSpace ℝ (Fin 2)`, `Plane = Bundle.Trivial B₂ F₂`, `Scalar = Bundle.Trivial B₂ ℝ`. The held and residual targets both use `Scalar`. Their total spaces, smooth vector-bundle structures and Hilbert models are the usual ones. The fiber of the held kernel is the subtype of `Plane b` annihilated by its actual row.

| Private name | Definition |
|---|---|
| `coord i` | `PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : F₂ →L[ℝ] ℝ` |
| `planeHeld b` | `coord 1 : Plane b →L[ℝ] Scalar b` |
| `planeTest b` | `(coord 0).comp (planeHeld b).ker.subtypeL : (planeHeld b).ker →L[ℝ] Scalar b` |
| `ell` | `coord 0 + coord 1 : F₂ →L[ℝ] ℝ` |
| `planeMetric` | `ContMDiffRiemannianMetric 𝓘(ℝ, B₂) ∞ F₂ Plane` with constant field `(innerSL ℝ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ) + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ell ell` |
| `planeHeld_onto b` | The preimage of $t$ is `EuclideanSpace.single 1 t`. |
| `planeP b` | `(Phase1.bundleMetricProjection planeMetric ℝ planeHeld b).codRestrict (planeHeld b).ker (Phase1.bundleMetricProjection_mem planeMetric ℝ planeHeld b (planeHeld_onto b))` |
| `planeA b` | `(planeTest b).comp (planeP b) : Plane b →L[ℝ] Scalar b` |

The prescribed form is $g(v,w)=\langle v,w\rangle+(v_0+v_1)(w_0+w_1)$. Its matrix in the ordinary axes is $\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$. The second term on the diagonal is nonnegative, so $g(v,v)\ge\|v\|^2$. This gives positivity for nonzero vectors and the original-norm bound of one on the unit sublevel. The latter verifies the metric's von Neumann boundedness. Real inner-product symmetry and commutativity of real multiplication give symmetry.

The smoothness fields are internal proofs on actual total spaces. On a subsingleton source, each map equals its constant value at zero, including the actual Hom sections of the metric, of `planeHeld` and of `planeTest`. Smoothness follows from `contMDiff_const` after function extensionality. In the test-kernel case install the exact UT29 prebundle
`euclideanModelPrebundle (bundleKernelPrebundle F₂ ℝ 𝓘(ℝ, B₂) Plane Scalar planeHeld hH planeHeld_onto)`
and its native topology, fiber-bundle and vector-bundle instances before stating the Hom smoothness. Its actual model is `EuclideanSpace ℝ (Fin (Module.finrank ℝ F₂ - Module.finrank ℝ ℝ))`. No independent identification of the kernel bundle with a trivial line is needed.

```lean
theorem nondiagonal_metric_kernel_extension :
    ContMDiff 𝓘(ℝ, B₂) (𝓘(ℝ, B₂).prod 𝓘(ℝ, F₂ →L[ℝ] ℝ)) ∞
        (fun b => TotalSpace.mk' (F₂ →L[ℝ] ℝ)
          (E := fun a => Plane a →L[ℝ] Scalar a) b (planeA b)) ∧
      (∀ b, (planeA b).comp (planeHeld b).ker.subtypeL = planeTest b) ∧
      (∀ (b : B₂) (v : Plane b), planeA b v = v 0 + v 1 / 2) ∧
      (∀ b, planeA b (EuclideanSpace.single 1 (1 : ℝ)) = 1 / 2) ∧
      ∀ b, Function.Surjective ((planeA b).toLinearMap.domRestrict (planeHeld b).ker)
```

Apply UT29 once to the private data. Retain its ambient Hom smoothness and equality of restricted continuous linear maps. For an arbitrary $v$, the second coordinate of $P_bv$ vanishes by its actual kernel membership. Test UT29's orthogonality on the first unit axis, which belongs to that kernel. Using `EuclideanSpace.inner_single_right` gives $2(v_0-(P_bv)_0)+v_1=0$. Evaluation of the private definition of $A$ therefore gives the public formula for every ambient vector and $A_b(e_1)=1/2$. Finally $t e_0$ witnesses surjectivity of the actual kernel test map; feed this to UT29's last conjunct to obtain the public restricted surjectivity for the same $A$. The nonzero cross-coordinate reading distinguishes the prescribed metric from the original Euclidean metric.

## Verification boundary

Before the independent Lean invocation, verify both successful producer source hashes and both imported objects. Use the existing shared lock and strict warning settings; retain the exact reader source, complete native axiom output, strict process status and input hashes on every actual attempt. The planned reader will query the four names above. These examples consume actual real metric operators. They supply no reference epimorphism on the manuscript's physical kernel, physical angular endpoint, or proof of the global embedding theorem.
