# Coordinate words and exact normal symbols on the sphere Hardy space

## Ownership and pinned inputs

The fixed main read on 2026-12-05 was `34a18f1881a9e78410d4623d8298d5486ad86232`. All 374 comments of Issue 1 through `7444875334` were searched for the word, adjoint and mixed-symbol endpoints. B04's published M5 identifies the actual coordinate Toeplitz operators with the Hardy shifts. M6a, registered in `7444801314`, gives density of the generated star algebra. B04's H5 `HardyWords.lean` defines `holomorphicWord a` and `normalMonomial β α`. The exact bridge from an actual mixed continuous sphere symbol to the latter coefficient operator remains open in this inventory.

B03 owns CP21 under `7444330437`. Its latest report `7444711135` describes a successful local producer and pending publication. Both fixed-ref reads, `CriticalEmbedding/CompactParametrix/LpMultiplierAdjoint.lean` and `LpMultiplierAdjointChecks.lean`, returned HTTP 404 at this main. The intended single public theorem is:

```lean
theorem CriticalEmbedding.CompactParametrix.adjoint_holderL_mul
    {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : MeasureTheory.Measure α) (f : MeasureTheory.Lp 𝕜 ∞ μ) :
    (((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) f).adjoint =
      ((ContinuousLinearMap.mul 𝕜 𝕜).holderL μ ∞ 2 2) (star f)
```

The first file proposed here can use the published M5 and H5 immediately after registration. The second requires an immutable main commit containing the actual CP21 producer. At that point the root should fetch both full source files, check the namespace and signature, and record their Git blob IDs before releasing the dependency. The CP21 checks' continuous-symbol example is a consumer of the unique arbitrary-measure theorem.

## SphereCoordinateWords.lean

Direct project imports `CriticalEmbedding.NewBatch04.SphereCoordinateShift` and `CriticalEmbedding.NewBatch04.HardyWords`. The four proposed public declarations are in `CriticalEmbedding.NewBatch04`.

```lean
def sphereCoordinateWord {m : ℕ} (a : List (Fin m)) : C(ComplexUnitSphere m, ℂ) :=
  (a.map (sphereCoordinate m)).prod

theorem sphereCoordinateWordMultiplier_mem {m : ℕ} (hm : 0 < m)
    (a : List (Fin m)) (v : SphereHardySpace hm) :
    sphereSymbolMultiplier hm (sphereCoordinateWord a) v.val ∈ sphereHardySubmodule hm

theorem sphereToeplitz_coordinateWord_intertwines {m : ℕ} (hm : 0 < m)
    (a : List (Fin m)) (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm (sphereToeplitz hm (sphereCoordinateWord a) v) =
      holomorphicWord a (sphereHardyCoefficientUnitary hm v)

theorem sphereToeplitz_mul_coordinateWord {m : ℕ} (hm : 0 < m)
    (f : C(ComplexUnitSphere m, ℂ)) (a : List (Fin m)) :
    sphereToeplitz hm (f * sphereCoordinateWord a) =
      sphereToeplitz hm f * sphereToeplitz hm (sphereCoordinateWord a)
```

`sphereSymbolMultiplier_coeFn` gives on the ambient `A = Lp ℂ 2 σ` both `M_1 x = x` and `M_(fg) x = M_f (M_g x)`. Prove these by `Lp.ext` and the three a.e. representative formulas in the product case, using `ContinuousMap.mul_apply` and `mul_assoc`. Both formulas can remain private. For the empty word the symbol is one and `T_1 = 1` by `starProjection_eq_self_iff` on the Hardy subspace. At `j :: a`, the ambient action is `M_j (M_a v)`. The induction hypothesis gives actual membership of `M_a v`, allowing it to be supplied to `sphereCoordinateMultiplier_mem`. Once membership is known, M5's `sphereToeplitz_apply` and `Submodule.starProjection_eq_self_iff` identify `↑(T_a v)` with `M_a v`. Applying this fact just to the **right** factor proves the fourth theorem for arbitrary `f`, with the projection retained after `M_f`. Induction now proves intertwining through `sphereToeplitz_coordinate_intertwines` and `holomorphicWord_cons`, which gives the left action `S_j (holomorphicWord a (U v))`. The product and intertwining lemmas may be ordered oppositely in the source to avoid mutual dependencies.

The symbol definition includes the empty sphere in dimension zero. The operator theorems use the actual normalized sphere measure and therefore take `hm`. The right factor is always a holomorphic coordinate word in the exact product law.

## SphereNormalSymbols.lean, after CP21 publication

Direct project imports `SphereCoordinateWords` and B03 `LpMultiplierAdjoint`. `normalMonomial` is already in the module-format `HardyWords`; this leaf need not import the downstream legacy finite compact calculus. Three proposed public declarations suffice:

```lean
theorem sphereSymbolMultiplier_adjoint {m : ℕ} (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    (sphereSymbolMultiplier hm f).adjoint = sphereSymbolMultiplier hm (star f)

theorem sphereToeplitz_adjoint {m : ℕ} (hm : 0 < m) (f : C(ComplexUnitSphere m, ℂ)) :
    letI : CompleteSpace (SphereHardySpace hm) := by
      change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
      infer_instance
    (sphereToeplitz hm f).adjoint = sphereToeplitz hm (star f)

theorem sphereToeplitz_normalMonomial_intertwines {m : ℕ} (hm : 0 < m)
    (β α : List (Fin m)) (v : SphereHardySpace hm) :
    sphereHardyCoefficientUnitary hm
        (sphereToeplitz hm (star (sphereCoordinateWord β) * sphereCoordinateWord α) v) =
      normalMonomial β α (sphereHardyCoefficientUnitary hm v)
```

1. Set `σ := complexSphereProbability hm`, `F := ContinuousMap.toLp ∞ σ ℂ f`, and use B03's literal `adjoint_holderL_mul σ F`. Identify `star F` with `ContinuousMap.toLp ∞ σ ℂ (star f)` by `Lp.ext`, `Lp.coeFn_star`, and the two `ContinuousMap.coeFn_toLp` formulas. The continuous function star is pointwise complex conjugation. This exact specialization preserves the original M5 multiplier.
2. Let `K := sphereHardySubmodule hm`, `ι := K.subtypeL`, `π := K.orthogonalProjectionOnto`. The existing definition of the Toeplitz operator is `π.comp ((M_f).comp ι)`. `ContinuousLinearMap.adjoint_comp`, `Submodule.adjoint_subtypeL` and `Submodule.adjoint_orthogonalProjectionOnto` turn its adjoint into `π.comp ((M_f).adjoint.comp ι)`. Substitute the ambient theorem. `CompleteSpace K` comes from the actual closed polynomial range, as in M5. The local `letI` in the displayed signature produces this structure and adds no parameter.
3. Write `W_a := sphereCoordinateWord a`, `U := sphereHardyCoefficientUnitary hm`. The preceding right-factor identity gives `T_(star Wβ * Wα) = T_(star Wβ) * T_Wα = (T_Wβ).adjoint * T_Wα`. For transport, the pinned Mathlib `LinearIsometryEquiv.conjStarAlgEquiv` and `conjStarAlgEquiv_apply_apply` (`Analysis/InnerProductSpace/Adjoint.lean`, lines 906–911) send operators on the same Hardy closure to coefficient-space operators and preserve multiplication and adjoint. Apply the holomorphic intertwining to `U.symm x` and use `ContinuousLinearMap.ext` to identify `U.conjStarAlgEquiv (T_Wa)` with `holomorphicWord a`. Transporting the exact mixed product gives `(holomorphicWord β).adjoint * holomorphicWord α`, the existing definition of `normalMonomial β α`. This proof keeps the antiholomorphic factor on the left and needs no invariance for that factor or for the mixed symbol.

The empty antiholomorphic word recovers the holomorphic identity. Taking both words empty gives the identity operator. Multiplication of two mixed symbols modulo compacts and passage from finite sums to arbitrary continuous symbols use the existing H5 compact-error calculus and the new M6a density theorem downstream. They are separate conclusions from these exact word formulas. This draft contains no claim or production source.
