# Compact multiplicative defect for continuous scalar sphere symbols

The fixed manuscript at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1698–1707, gives a product formula modulo compacts for the compression of multiplication to the Hardy space. The target here is the actual bounded operator on `SphereHardySpace hm` for arbitrary scalar `f,g : C(ComplexUnitSphere m, ℂ)`, in the manuscript order `T f * T g - T (f*g)`. Its only dimensional hypothesis is the existing `hm : 0 < m` required by the sphere probability.

## Ownership and imports

The public main read returned `7170a6bf73ce656de91a95354f95de7cc25feb16`. The Issue 1 inventory contained 386 comments through `7445090007`. Original window 6's explicit handoff `7441337559` assigns concrete continuous-symbol applications to B04 and provides its generic compactness and norm-limit calculus. B03's `7444999027` provides CP21 and explicitly designates its continuous-symbol compactness discussion as independent review. B04's `7445055345` reserves M6c/d and identifies the continuous compact defect as downstream. The inspected B04, original P02, and B03 producer trees show no existing concrete theorem for the mixed-word defect, its extension to the generated sphere coordinate algebra, or arbitrary continuous sphere symbols.

The M6c source `SphereNormalSymbols.lean` supplies `sphereToeplitz_normalMonomial_intertwines`, and M6d `SphereNormalSymbolSpan.lean` supplies the exact linear span and its uniform density. Both have passed their own strict compilation, Lake build and native checks. The coefficient-space producer `MonomialToeplitz.lean` (SHA-256 `b8702b92c17e1393aba3147d6ec69178cf68bd5d6650bb57a8b71cb138439c6a`), its `CompactCongruence.lean` dependency, and original window 6's `SignedPencils/P02/CompactCommutators.lean` each begin with plain `import` and lack a module header. The proposed two sources and their downstream combined query must therefore use legacy `import` throughout. Keep all existing producers unchanged. The first source imports:

```lean
import CriticalEmbedding.NewBatch04.SphereNormalSymbols
import CriticalEmbedding.NewBatch04.SphereNormalSymbolSpan
import CriticalEmbedding.NewBatch04.MonomialToeplitz
```

The second imports:

```lean
import CriticalEmbedding.NewBatch04.SphereNormalSymbolCompact
import CriticalEmbedding.SignedPencils.P02.CompactCommutators
import Mathlib.Topology.Sequences
```

## Leaf 1. Mixed words and their algebraic span

Proposed source `SphereNormalSymbolCompact.lean`, namespace `CriticalEmbedding.NewBatch04`. Two public theorems, no additional public definition.

```lean
theorem sphereToeplitz_normalWord_defect_compact {m : ℕ} (hm : 0 < m)
    (β α δ γ : List (Fin m)) :
    let f := star (sphereCoordinateWord β) * sphereCoordinateWord α
    let g := star (sphereCoordinateWord δ) * sphereCoordinateWord γ
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g))

theorem sphereToeplitz_adjoin_defect_compact {m : ℕ} (hm : 0 < m)
    (f g : C(ComplexUnitSphere m, ℂ))
    (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m)))
    (hg : g ∈ StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))) :
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g))
```

1. For the word pair let `U := sphereHardyCoefficientUnitary hm`. Multiplying the two continuous symbols gives exactly `star (sphereCoordinateWord (β ++ δ)) * sphereCoordinateWord (α ++ γ)`. Expand the existing list-word definition with `List.map_append`, `List.prod_append`, and `star_mul`. Commute the scalar function factors in the commutative continuous-function algebra. The ordering of bounded operators stays as displayed.
2. On coefficient space set `K := normalMonomial β α * normalMonomial δ γ - normalMonomial (β ++ δ) (α ++ γ)`. The actual `IsCompactOperator K` is H5's `normalMonomial_mul_compact` after unfolding `compactCongruent`. For every sphere Hardy vector `v`, M6c applied successively to the two factors and their appended word gives `U ((T f * T g - T (f*g)) v) = K (U v)`. Here `map_sub` uses linearity of the same unitary. Pointwise application of `U.symm` identifies the defect with `U.symm ∘ K ∘ U`. Use `IsCompactOperator.comp_clm` with `U.toLinearIsometry.toContinuousLinearMap` and `IsCompactOperator.clm_comp` with the corresponding CLM of `U.symm`. These two lemmas return compactness of function compositions, so function extensionality gives a direct transport. H5's existing `finiteNormalPolynomial_mul_compact` also covers every explicit finite coefficient sum, including the empty sum. The span proof below makes the passage to actual sphere-algebra membership directly without a second finite coefficient-space theorem.
3. Regard `hf,hg` as membership in the adjoin's underlying submodule. M6d's `sphereCoordinates_adjoin_eq_span_normalSymbols` changes both to membership in the span of actual normal symbols. Apply Mathlib `Submodule.span_induction₂` (the pinned binary form of the two span inductions) to the concrete compact-defect predicate. On two generators obtain the word pairs from the two `Set.range` witnesses, then apply the first theorem. Zero on either side has zero defect. Since `sphereToeplitz hm` is a bundled complex CLM, `map_add` and `map_smul` and distributivity show the defect is separately complex-linear. Addition and scalar multiplication preserve compact operators by `IsCompactOperator.add` and `IsCompactOperator.smul`. The right scalar relation follows by evaluating at a Hardy vector and using linearity of the left operator. In particular no commutativity of bounded operators is used. Conjugation inside the word definition does not affect this bilinearity in the two full symbols.

## Leaf 2. Uniform limits of actual sphere symbols

Proposed source `SphereContinuousSymbolCompact.lean`, namespace `CriticalEmbedding.NewBatch04`. One public theorem.

```lean
theorem sphereToeplitz_continuous_defect_compact {m : ℕ} (hm : 0 < m)
    (f g : C(ComplexUnitSphere m, ℂ)) :
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g))
```

1. Let `P` be the adjoin's underlying submodule from Leaf 1. M6d's exact span equality and `sphereNormalSymbolSpan_dense m` give `P.topologicalClosure = ⊤`. Apply `Submodule.dense_iff_topologicalClosure_eq_top.mpr` to obtain `Dense (P : Set C(ComplexUnitSphere m, ℂ))`. The ambient sup-norm space is metrizable. Twice apply `mem_closure_iff_seq_limit.mp` to membership of `f` and `g` in its set closure. This supplies actual sequences `fₙ,gₙ`, their membership in `P` at every index, and uniform convergence to `f,g` along `Filter.atTop` on `ℕ`.
2. Use the existing completeness of the original sphere Hardy closure locally in the proof, as in `SphereToeplitz.lean`:

   ```lean
   letI : CompleteSpace (SphereHardySpace hm) := by
     change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
     infer_instance
   ```

   `(sphereToeplitz hm).continuous.continuousAt.tendsto` composed with the two convergences supplies `T fₙ → T f` and `T gₙ → T g` in operator norm. `hfT.mul hgT` for the two *symbol* limits gives `fₙ*gₙ → f*g`; compose with the same symbol-to-operator continuity to get `T(fₙ*gₙ) → T(f*g)`. Leaf 1 gives `IsCompactOperator (T fₙ * T gₙ - T(fₙ*gₙ))` at every index.
3. Feed those three limits and `Filter.Eventually.of_forall` of the pointwise compactness to `CriticalEmbedding.SignedPencils.P02.compact_multiplicative_defect_of_tendsto`, from `CompactCommutators.lean:100`. Its only extra typeclass input here is the just-established completeness (and the standard nontrivial `atTop` filter on `ℕ`). The resulting compact operator has the exact target on `SphereHardySpace hm`.

The two proposed leaves contain three audited public targets. The first can be built and audited independently of the second. The combined native query should import the second with plain `import` and list exactly these three names. Matrix-valued continuous symbols, an equivariant action, and Fredholm/index consequences have additional inputs and keep their own owners. This is a pre-registration plan; its three proposed Lean declarations have not been compiled.
