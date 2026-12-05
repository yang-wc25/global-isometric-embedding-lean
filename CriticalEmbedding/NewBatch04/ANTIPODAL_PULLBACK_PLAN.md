# Antipodal pullback on the actual sphere, Hardy closure and Toeplitz symbols

At fixed main `11083a2da31f38a2bfd40eb43c0009b0eda7e1db`, Issue 1 had 408 comments through `7445443473`. K9's `7445246773` leaves the identification with sphere pullback open. B03's `7445340693` owns the arbitrary-measure, arbitrary-Hölder-triple pullback theorem and explicitly reserves B04's actual sphere/Hardy specialization. Fixed-ref reads of both `CompactParametrix/LpPullback.lean` and `LpPullbackChecks.lean` returned HTTP 404. The B03 live source already contains its intended `compMeasurePreserving_holder`, quoted in that registration. The original P02 antipodal setoid and projective sign-line sources give continuous quotient data. Searches of the public project and original P02 and B03 live Lean sources found no actual `(complexSphereProbability hm, sphereHardySubmodule hm, sphereHardyCoefficientUnitary hm)` antipodal identification.

Use `S := ComplexUnitSphere m`, `μ := complexSphereProbability hm`, `A := Lp ℂ 2 μ`, `K := sphereHardySubmodule hm`, `H := SphereHardySpace hm`, `U := sphereHardyCoefficientUnitary hm`, `τ := hardyDegreeInvolution m`, `T := sphereToeplitz hm`, `M := sphereSymbolMultiplier hm` in the signatures below. These abbreviations are for the plan only. `negS : C(S,S)` means the existing negation operation bundled as `⟨fun u => -u, continuous_neg⟩`. The normalization requires `hm : 0 < m` only where `μ` occurs. Pinned Mathlib `Analysis/Normed/Group/BallSphere.lean` already defines involutive continuous negation on the sphere and `coe_neg_sphere`. No new sphere homeomorphism or probability is needed.

## A. SphereAntipodalPullback.lean, four targets

Import only `SphereRotations` and the named Mathlib sphere-negation and Lp APIs if necessary. Work in `CriticalEmbedding.NewBatch04`. The following binders use `{m : ℕ}` and `(hm : 0 < m)`.

```lean
theorem sphereNeg_measurePreserving : MeasurePreserving (fun u : S => -u) μ μ

def sphereAntipodalLp : A →ₗᵢ[ℂ] A :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun u : S => -u) (sphereNeg_measurePreserving hm)

theorem sphereAntipodalLp_coeFn (x : A) :
  ⇑(sphereAntipodalLp hm x) =ᵐ[μ] fun u => x (-u)

theorem sphereAntipodalLp_involutive : Function.Involutive (sphereAntipodalLp hm)
```

Take the M3 phases `fun _ : Fin m => (-1 : Circle)`. `sphereRotation_apply_val`, `coordinateRotation_apply`, `Subtype.ext`, `PiLp.ext` and multiplication by `-1` identify this actual sphere rotation with `u ↦ -u`. Thus `sphereRotation_measurePreserving` proves the first target for the exact normalized measure. `Lp.compMeasurePreservingₗᵢ` (`MeasureTheory/Function/LpSpace/Basic.lean:666`) supplies complex linearity and norm preservation. Its representative is `Lp.coeFn_compMeasurePreserving` (line 606). For the square, use `Lp.compMeasurePreserving_comp_apply` (line 638) backwards, rewrite `Neg.neg ∘ Neg.neg = id` by `neg_neg`, and apply `Lp.compMeasurePreserving_id_apply`. This also proves surjectivity; callers needing an equivalence can use `LinearIsometryEquiv.ofSurjective` with `Function.Involutive.surjective`. A separate public equivalence or norm lemma would add no mathematical content.

## B. SphereHardyAntipodal.lean, three targets

Import `SphereAntipodalPullback`, `SphereHardyUnitary` and `HardyDegreeInvolution`. Use these three concrete statements:

```lean
theorem sphereAntipodalLp_mem (v : H) : sphereAntipodalLp hm v.val ∈ K

def sphereHardyAntipodal : H →ₗᵢ[ℂ] H

theorem sphereHardyAntipodal_intertwines (v : H) :
  U (sphereHardyAntipodal hm v) = τ (U v)
```

The restricted isometry's actual value is `⟨sphereAntipodalLp hm v.val, sphereAntipodalLp_mem hm v⟩`; the ambient value is definitionally the pullback. Prove membership and intertwining from a single internal equality of continuous linear maps with source `HardySpace m` and target `A`. With `ι := K.subtypeL`, the equality is `R ∘ ι ∘ U.symm = ι ∘ U.symm ∘ τ`, where `R` is the ambient pullback. Use the appropriate `.toContinuousLinearMap` on the isometries. The public membership follows by evaluating at `U v` and exhibiting `U.symm (τ (U v))`. Subtype extensionality and applying `U` give the third statement for the actual restriction. By ambient involutivity, `K.map R.toLinearMap = K`: forward inclusion is membership; the reverse uses `R y` as a preimage of `y` for each `y ∈ K`. This equality can be proved where the projection is consumed.

For the internal operator equality, `lp.ext_continuousLinearMap (by norm_num)` is already used in `HardyModel` and K9. It reduces the proof to `lp.single 2 a z` for arbitrary `z : ℂ`. Write `α := (hardyExponentEquiv m).symm a`, `p_z := MvPolynomial.monomial α (z / (hardyMonomialNorm a : ℂ))`. N2's `polynomialHardy_single` is the exact preimage. M4's `sphereHardyCoefficientUnitary_symm_polynomial` rewrites `U.symm (lp.single 2 a z)` to the actual restricted evaluation of `p_z`. K9 `_single` gives sign `s := (-1 : ℂ)^degree a` and the same formulas describe the right side using `p_(s*z)`. Use `Lp.ext`, the `R` representative, `spherePolynomialLp_coeFn` for each polynomial, and `hneg.quasiMeasurePreserving.ae_eq_comp` to transport the evaluation's exceptional set through negation. M4a `spherePolynomialContinuous_monomial` identifies each pointwise value as its ordinary coefficient times `complexMonomial a u.val`. M3 `complexMonomial_rotate` at the already identified `-1` phases gives `complexMonomial a (-u.val) = s * complexMonomial a u.val`, because `Finset.prod_pow_eq_pow_sum` and `degree` identify the phase product. Associativity and commutativity of complex multiplication give `(s*z)/d = s*(z/d)` also at `z=0`. This uses neither a Hardy-invariance premise nor a choice of a different unitary.

## C. SphereAntipodalToeplitz.lean, three targets after CP23 publication

Import `SphereHardyAntipodal`, `SphereToeplitz` and the immutable published `CriticalEmbedding.CompactParametrix.LpPullback`. Let `R := sphereAntipodalLp hm` and `R_H := sphereHardyAntipodal hm`. The proposed public targets expose the actual operator for each symbol and its compressed action:

```lean
theorem sphereSymbolMultiplier_antipodal (f : C(S, ℂ)) (x : A) :
  R (M f x) = M (f.comp negS) (R x)

theorem sphereHardyProjection_antipodal (x : A) :
  R (sphereHardyProjection hm x) = sphereHardyProjection hm (R x)

theorem sphereToeplitz_antipodal (f : C(S, ℂ)) (v : H) :
  R_H (T f v) = T (f.comp negS) (R_H v)
```

B03's CP23 `compMeasurePreserving_holder φ hφ B u v` has output exactly `Lp.compMeasurePreserving φ hφ (B.holder r u v) = B.holder r (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v)`. Specialize `B` to `ContinuousLinearMap.mul ℂ ℂ`, the indices to `(∞,2,2)`, and `u` to `ContinuousMap.toLp ∞ μ ℂ f`. Identify the pulled-back `L∞` function with `toLp ∞ μ ℂ (f.comp negS)` by its a.e. representative and the same `ae_eq_comp`. For the second theorem, pinned Mathlib `LinearIsometry.map_starProjection` (`Analysis/InnerProductSpace/Projection/Basic.lean:340`) sends `K.starProjection` to `(K.map R.toLinearMap).starProjection`. Use the proved equality of actual submodules from B and the completeness from M4's closed polynomial range. Invoke this pinned theorem directly. The last target follows by `Subtype.ext`, `sphereToeplitz_apply`, and the two preceding identities. Combining it with B yields `τ (U (T f v)) = U (T (f.comp negS) (U.symm (τ (U v))))`, so the sign and the antipodal symbol refer to the same Hardy model. That one-line consequence can stay internal unless a downstream consumer needs it named.

A and B can be registered without waiting for CP23. C must wait for a fixed published CP23 producer and full source readback. These sources concern sphere pullback, its actual restriction, and Toeplitz covariance; Γ and Θ, mixed-symbol compactness, and the original sign-sector Fredholm/index machinery remain in their own producer modules. This is a read-only plan without a production or verification claim.

## Phase-one registration scope

Root and the original independent reviewer read the complete plan before the four proposed production paths existed. The fresh publication baseline is 51681b9c78719bddd0a582f88438f776152a0541; its full 134-file readback and entire parent-child tree diff are verified. The Issue scan covers all 411 comments through 7445492793. No new matching producer was found. The original three direct agents continue. This plan is frozen before Issue registration and before production begins.

Only leaves A and B, seven public declarations across two sources, are being registered now. Leaf C remains deferred until the unique CP23 producer is published and fully read back at an immutable commit. No generic pullback, orthogonal-projection naturality or Fredholm/index producer is claimed here.
