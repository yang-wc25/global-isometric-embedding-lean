# Candidate AH35 · nonzero scaling of the fixed-reference Schur residual

One proposed theorem in `CriticalEmbedding/NewBatch01/SchurScaling/Basic.lean`. The reference operator and its kernel, range, complement and range section are held fixed. The nearby operator is multiplied by a nonzero real scalar.

## Complete proposed Lean head

```lean
import Upgrade.RankQSchur

noncomputable section

open GlobalEmbedding.Upgrade

namespace CriticalEmbedding.NewBatch01

theorem rankQSchur_smul_and_pivot_iff
    {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (B₀ C : S →L[ℝ] W) {a : ℝ} (ha : a ≠ 0) :
    ((rankQBlockA B₀ (a • C)).IsInvertible ↔ (rankQBlockA B₀ C).IsInvertible) ∧
      rankQSchur B₀ (a • C) = a • rankQSchur B₀ C

end CriticalEmbedding.NewBatch01
```

## Exact upstream classes

The pinned Upgrade source file declares finite dimensionality of both spaces in its surrounding section. Its compiled constants abstract fewer instances. A read-only export of the existing `Upgrade.RankQSchur.olean` inspected the kernel binder chains of `rankQRangeSection`, `rankQBlockA` and `rankQSchur`. In all three, the actual instance sequence is

```lean
[NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
[NormedAddCommGroup W] [InnerProductSpace ℝ W]
```

There is a single `FiniteDimensional` binder, before the two structure binders for `W`. The proposed head consequently permits infinite-dimensional, incomplete `W`. The export read the already-built module and exited zero. No candidate Lean source was created for this check. The upstream source is from `globalEmbedding` revision `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, source SHA256 `2966b612b433a02235d9e8840775fd5c4f33d4ef1d917d83cf5bdf1aa062e08a`, canonical module SHA256 `8a0a3bd090f63dbc8988cdafc9b8c06cb224ced4510ac706e0ba56b275ad39b5`.

## Reuse and proof

Write `A,N,M,D` for the four blocks at `B₀,C` and put primes on those evaluated at `B₀,a • C`. The output type on both sides is literally `B₀.ker →L[ℝ] B₀.rangeᗮ`.

| Step | Direct existing API | Exact use |
| --- | --- | --- |
| Fixed blocks | Upgrade `rankQBlockA`, `rankQBlockN`, `rankQBlockM`, `rankQBlockD` and Mathlib `ContinuousLinearMap.comp_smul`, `ContinuousLinearMap.smul_comp` | Each block is a composition of the input operator with the same fixed section/inclusion and projection. Thus all four primed blocks are the corresponding scalar multiples. No new choice of a complement or right inverse occurs. |
| Scaling on the actual range | `ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)`, `ContinuousLinearEquiv.smulLeft_apply_apply`, `Units.smul_def` | Use this existing equivalence `u : B₀.range ≃L[ℝ] B₀.range`. Its underlying map acts by `a • ·`. Express `A' = u.toContinuousLinearMap.comp A` and `N' = u.toContinuousLinearMap.comp N`. |
| Same pivot domain | Mathlib `ContinuousLinearMap.isInvertible_equiv_comp` | Rewriting the primed pivot by the previous identity reduces its invertibility exactly to that of the original pivot. |
| Totalized inverse | Mathlib `ContinuousLinearMap.inverse_equiv_comp` | It gives `(u ∘L A).inverse = A.inverse ∘L u.symm` for every `A`. Applied after `N' = u ∘L N`, the middle maps cancel at each vector by `u.symm_apply_apply`. Thus `A'.inverse.comp N' = A.inverse.comp N`. This also covers the singular case of Mathlib's total inverse. |
| Actual residual | Upgrade `rankQSchur` and Mathlib `smul_sub` | Its formula is `D - M.comp (A.inverse.comp N)`. Substitution of the unchanged middle factor and the two scaled outside blocks gives `a • rankQSchur B₀ C`. |

In particular there is no pivot-invertibility premise. Scalar zero cannot be admitted in general in the pivot equivalence. The zero-dimensional range case is included without an additional case split. The proof does not identify `rankQSchur (a • B₀) (a • C)` with anything: changing the first argument changes the chosen splitting and the dependent output type.

## Downstream application

For the material pencil of AH32 use its original `M₀` as `B₀`. For an AH33 family take `C = L p (ξ (p,z))` in the same central chart. AH33 gives `L p (ν (p,z)) = a (p,z) • C`; its positive raw cometric reading and the definitions of `a` and `Real.sqrt` give the required nonzero scalar. Specialization is pointwise, so a material- and angle-dependent scalar is allowed. The pivot domains agree pointwise and the normalized residual is the same scalar multiple in the fixed output space. The zero sets therefore agree, including at singular pivots when evaluating the total residual. A geometric use of the Schur chart can still keep its own invertible-pivot guard. No statement about a moving residual's rank, derivative, signs, or surjectivity is an extra assumption or output of this lemma.

## Ownership and neighboring interfaces

At target `983d15ea009d299b36681396c7c952d5fdad224f`, the public candidate path returned 404. All 465 Issue 1 comments through `7446950862` were checked alongside the pinned source and project declarations. No exported result combining literal fixed-reference residual scaling with exact pivot-domain invariance was found.

| Owner or source | Already supplied |
| --- | --- |
| Pinned Upgrade `RankQSchurDifferential` and `RankQSchurRank` | Smoothness, differential, kernel equivalence and rank formula on their specified domains. |
| Pinned `Round2/GaugeOrbit.lean` | `rankQSchur_fderiv_target_orbit_zero` for infinitesimal target changes at an actual regular Schur zero. This derivative does not give the finite scalar identity at arbitrary `C`. |
| B01 PC1 `Continuation/PencilSchurBlock.lean`, AH32, AH33 | Coordinate rank and local differential of an affine pencil, the moving family's actual material/angle Schur differential, and scalar normalization of the actual central-model input operator, respectively. |
| Original #6 `SignedPencils/P04/SchurFamilyLift.lean` | A smooth lift of a prescribed small Schur block in an existing coordinate chart. Original P04/P05 retains physical opening and sign claims. |
| B04 | Its Hardy and Koszul normalization and Fredholm antipodal modules use distinct operators. They contain no matching `rankQSchur` scalar identity. |

The only planned dependency is the published, pinned `Upgrade.RankQSchur` module and its Mathlib imports. The candidate does not depend on an unpublished B01 measure or Schur module.
