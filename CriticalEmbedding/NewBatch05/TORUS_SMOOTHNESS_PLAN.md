# Regularity of the actual radian row and its finite real polynomial

The proposed source is `CriticalEmbedding/NewBatch05/TorusSmoothness.lean`, with one public declaration `CriticalEmbedding.NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial`. Its first conclusion gives all-order regularity of the original angle-valued row and of its original real cosine and sine. The second gives the same regularity for the existing Installation polynomial for every pair of finitely supported real coefficient tables. Both conclusions include analytic order $ω$ and smooth order $∞$. This is a pre-claim source inventory and implementation plan. No new Lean source or compiler invocation accompanies it.

## Proposed complete public header

```lean
import CriticalEmbedding.NewBatch05.AngleAtlas
import CriticalEmbedding.Installation.TerminalHaar
import GlobalEmbedding.Paper.FreeFiniteProductManifold
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

noncomputable section

open Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch05

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

theorem contMDiff_integerRowCharacter_and_torusPolynomial
    (P : Type*) [Fintype P] (n : ℕ∞ω) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    (∀ k : P → ℤ,
      ContMDiff 𝓘(ℝ, P → AngleModel) (𝓡 1) n
        (fun θ : AngularTorus P => integerRowCharacter k θ) ∧
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n
        (fun θ : AngularTorus P => (integerRowCharacter k θ).cos) ∧
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n
        (fun θ : AngularTorus P => (integerRowCharacter k θ).sin)) ∧
    ∀ p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ),
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n (torusPolynomial p)

end CriticalEmbedding.NewBatch05
```

`AngleModel` is a private abbreviation for the one-dimensional Euclidean model already used by UT27 and the checked finite-product consumer. The two local chart instances are definitionally the exact ones in that consumer. The output uses the ordinary self model on $P\to\mathbb R^1$. The domain is the actual $2π$-periodic quotient in every coordinate. The finite coordinate count, integer row, complex-circle algebra and scalar polynomial together are sufficient; there are no norm, Haar, choice-of-lift, degree, or nonvanishing premises. [UT27](AngleAtlas.lean#L23) · [Existing finite-product consumer](ChecksHomAngle.lean#L205)

## What is already proved

| Source | Actual output and application |
|---|---|
| [Original integer row](../Coefficients/Continuation/TorsionCharacterDetection.lean#L19) and [physical lifted readings](../Coefficients/Continuation/PhysicalCharacterReadings.lean#L25) | `integerRowCharacter k θ` is the sum of integer multiples in the **given** additive group. Original Coefficients evaluates its real-phased specialization and differentiates the lifted real linear expression. These formulas do not introduce a smooth atlas on a general physical angular argument. |
| [Original Fourier evaluator](../Installation/TerminalHaar.lean#L74) | `torusPolynomial p θ` is the actual cosine sum on `p.1.support` plus the actual sine sum on `p.2.support`. Its Haar proof establishes local continuity of the angle-valued row by continuous integer scaling and finite summation, and uses existing continuity of physical cosine and sine. |
| [UT27 diffeomorphism](AngleAtlas.lean#L58) and [quotient reader](ChecksHomAngle.lean#L205) | `realAngleCircleDiffeomorph n` gives a diffeomorphism $e_n$ with literal forward function `Real.Angle.toCircle` for every $n$, inverse the original argument class. The previously checked reader proves all-order regularity of the coordinatewise quotient **from** $P\to\mathbb R$ **to** the physical torus, as well as the exact radian scaling. A map *out of* this target needs its own proof. |
| [UT31](FourierAngleBridge.lean#L15), [UT32](TorusPolynomialDensity.lean#L16), and [UT33](TorusSamplingWeights.lean) | These give the positive-character identity under period rescaling, scalar density, and target-independent finite sampling. UT31 registers a homeomorphism between the two periods. A homeomorphism by itself does not allow transfer of manifold regularity of functions in either direction. |
| [Mathlib analytic sphere and inclusion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L422) · [analytic circle group](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L563) · [smooth-map group](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L95) | `Circle` has an analytic Lie group instance, and the analytic Lie group provides `LieGroup (𝓡 1) n Circle` at every order. For any charted domain the bundled $C^n$ circle-valued maps form a commutative group, whose coercion to functions is a multiplicative homomorphism. This supplies finite products and **all integer powers**. |
| [Finite Pi charts](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FreeFiniteProductManifold.lean#L17) · [coordinate projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean#L383) | The exact chart instance is `piChartedSpace`; `free_finite_product_model_eq` proves that the Pi of self models equals the ordinary Pi self model. `contMDiff_apply` is the native evaluation theorem with source model `ModelWithCorners.pi` and an arbitrary factor. No alternative atlas or smoother lifted coordinate is needed. |

A local search of original Coefficients and Installation, all synchronized batches, and the pinned Mathlib/globalEmbedding sources found no public result supplying the four displayed properties on this native radian torus. Planar orbit derivatives and smooth real-coordinate matrix profiles in the pin concern their own domain/observable. The side condition for passing between ordinary chartwise and global data here is supplied by the already constructed finite-product atlas.

## Minimal proof DAG

1. **Coordinate maps.** In the proof install exactly the two local instances in the header, the existing `realAngle_isManifold n` and, as needed, `free_finite_product_isManifold (fun _ : P => AngleModel) (fun _ : P => Real.Angle) n`. Write $I_P=𝓘(ℝ,P\to\mathrm{AngleModel})$. For each $i$ use `contMDiff_apply` with `Ii := fun _ : P => 𝓡 1` to prove regularity of $\theta\mapsto\theta_i$. Rewrite its **source** model by `free_finite_product_model_eq`. Then `(realAngleCircleDiffeomorph n).contMDiff.comp` gives a bundled map
   `F i : C^n⟮I_P, AngularTorus P; 𝓡 1, Circle⟯` with value $(\theta_i).\mathrm{toCircle}$. The equal forward formula is `realAngleCircleDiffeomorph_apply n`; neither the quotient of the real line nor a real-valued argument is differentiated. [Existing Pi identity](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FreeFiniteProductManifold.lean#L24) · [Physical forward formula](AngleAtlas.lean#L93)

2. **One bundled angular character.** For each integer row $k$, take $G_k=\prod_{i:P}(F_i)^{k_i}$ in the existing commutative group of those bundled $C^n$ maps. Its certificate is simply `Gk.contMDiff`. For a query $θ$, the evaluation homomorphism is
   `(Pi.evalMonoidHom (fun _ : AngularTorus P => Circle) θ).comp ContMDiffMap.coeFnMonoidHom`, with source and target types supplied explicitly if elaboration needs them. `map_prod` and `map_zpow` yield $G_k(θ)=\prod_i((θ_i).\mathrm{toCircle})^{k_i}$. The operation takes an integer exponent in a genuine Lie group, so negative frequencies require no additional smooth-inverse or nonzero-complex-value lemma. [Bundled group](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L137) · [Coercion hom](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L95) · [Pi evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Pi/Lemmas.lean#L184)

3. **Relate it to the literal row algebraically.** Locally form `χ : Real.Angle →+ Additive Circle` with `toFun := fun θ => Additive.ofMul θ.toCircle`. Its zero and add laws are `Real.Angle.toCircle_zero` and `Real.Angle.toCircle_add` after exposing the type tag. Apply `map_sum χ` and `map_zsmul χ` to the original `integerRowCharacter_apply`, then apply `Additive.toMul` to that equality. The global lemmas `toMul_sum` and `toMul_zsmul` remove the type tag. This yields
   $$(\mathrm{integerRowCharacter}\ k\ θ).\mathrm{toCircle}=G_k(θ).$$
   This proof uses no auxiliary manifold instance on `Additive Circle` and no `LieAddGroup` instance on `Real.Angle`. The existing physical period and positive integer character are unchanged. [Physical addition/zero](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L348) · [Sum type tag](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean#L890) · [Integer multiple type tag](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/TypeTags/Basic.lean#L437)

4. **Recover the original quotient and its two real readings.** Compose $G_k$ with `(realAngleCircleDiffeomorph n).symm.contMDiff`. By Step 3 and `symm_apply_apply` its value is exactly `integerRowCharacter k θ`. For the scalar readings use the analytic inclusion `Circle → ℂ`: if typeclass inference does not recover the rank arithmetic, install locally `let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'` and use `contMDiff_coe_sphere` at `E := ℂ, n := 1, m := n`. Compose with the ordinary real continuous linear projections `Complex.reCLM`, `Complex.imCLM` (their `.contDiff.contMDiff` certificates). Apply `Real.Angle.coe_toCircle` to Step 3; real and imaginary parts give the physical `.cos` and `.sin` with the original positive sign. This proves the first three clauses for the same $k$. [Rank fact and existing circle instance](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L563) · [Complex coordinate of the physical circle value](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L344) · [Real coordinate projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Complex/Basic.lean#L152)

5. **Original finite real polynomial.** Unfold `TerminalHaar.torusPolynomial`. On `p.1.support`, multiply each cosine map from Step 4 by the constant real number `p.1 k` via `contMDiff_const.mul`, and sum by `ContMDiff.sum`. Repeat this on `p.2.support` using the sine map and `p.2 k`, and add the two smooth real functions. The supports may differ and either may be empty; no support comparison is necessary. When $P$ is empty the bundled product in Step 2 is the smooth constant one map, and the quotient row is zero. All proofs use the original finite-set operations under local classical instances. [Original two support sums](../Installation/TerminalHaar.lean#L74) · [Manifold finite products and sums](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Algebra/Monoid.lean#L427)

The first clause lets downstream consumers compose the actual integer angular map with other regular maps into or out of its quotient; the cosine and sine clauses apply directly to the original bases in Installation. The last clause certifies each scalar polynomial chosen by the approximation. The circle-valued and complex-valued characters also occur as proof intermediates and, if needed by a caller, directly follow by composing the first clause with the original diffeomorphism and sphere inclusion. No additional public accessor is proposed.

## Relation to slowly varying sections

For already selected sample angles and smooth slow sections, the existing `ContMDiff.const_smul_section` and `ContMDiff.sum_section` give smoothness of the actual frequency coefficient sections as finite linear combinations of those samples. To assemble on a product, pull the slow sections to the product by its first projection and compose the scalar angular cosines/sines from this candidate with its second projection. Native `ContMDiff.smul_section` and finite `sum_section` then give joint smoothness, at the common regularity order actually available for the slow coefficients. A merely smooth slow section supports joint $C^∞$; the pure angular theorem also supports $ω$. The present candidate does not assert the slow sections are analytic, nor does it produce a physical operator bound, angular modulus, reference epimorphism or enlarged endpoint. [Sampled coefficient reuse](SAMPLED_COEFFICIENT_SECTION_REUSE.md) · [Original physical handoff](../CompactParametrix/FIXED_ENERGY_FOURIER_HANDOFF.md)

## Provenance and gates

The synchronized project snapshot read was `68ef0ec26210aa910fc44cb3f0dc6615144e8c1d`. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. An all-pages Issue 1 read returned 479 comments through 7447322751, including the character conversion, density/sampling registration, and independent consumer packet. No matching native analytic polynomial claim appeared in that read. Neither this candidate nor its implementation is part of the registered five-query approximation packet. Owner and reviewers would independently confirm the full type, one-source scope, fresh claims and a separate source/import/axiom gate before any implementation. [UT31](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447007607) · [UT32–33](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447244013) · [Five-query packet](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447322751)
