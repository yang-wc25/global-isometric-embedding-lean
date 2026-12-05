# AH32 candidate · joint Schur differential on the central physical kernel

The candidate production path is `MovingSchur/Transport.lean`, with one public theorem. The source did not exist when this plan was written. The theorem would obtain the smooth kernel chart and the complete physical angular pencil once from AH30. For this same pair, every affine angular identification and every central angle have an explicit joint pivot domain and Fréchet derivative. The material term differentiates the whole pencil. The angle term evaluates the central pencil on the tangent to that affine angular chart.

## Exact proposed Lean statement

```lean
import CriticalEmbedding.NewBatch01.MovingPencil.Family
import Upgrade.RankQSchurDifferential

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D S V W P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxSynthPendingDepth 4 in
theorem exists_central_kernel_mixedStress_joint_schur_data
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] W)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)) :
    ∃ (c : KernelAtlasChart B (B p₀).ker p₀)
      (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker),
      c.domain ⊆ O ∧ c.inclusion p₀ = (B p₀).ker.subtypeL ∧
      c.coordinates = (B p₀).ker.orthogonalProjectionOnto ∧
      ContDiffOn ℝ ∞ L c.domain ∧ L p₀ = mixedStressRieszPencil j (B p₀) ∧
      (∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
        L p ξ = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (coordinatePencilOperator j ξ (c.inclusion p)) ∧
        (L p ξ).ker = (mixedStressPencil j (B p) ξ).ker) ∧
      ∀ (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (θ₀ : P),
        let M := fun w : D × P => L w.1 (e (1, w.2))
        let M₀ := M (p₀, θ₀)
        let Ω : Set (D × P) := (c.domain ×ˢ (Set.univ : Set P)) ∩
          M ⁻¹' {C | (rankQBlockA M₀ C).IsInvertible}
        let R := fun w : D × P => rankQSchur M₀ (M w)
        IsOpen Ω ∧ (p₀, θ₀) ∈ Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
          ∀ (δp : D) (δθ : P), fderiv ℝ R (p₀, θ₀) (δp, δθ) =
            rankQNormalBlock M₀
              (((fderiv ℝ L p₀) δp) (e (1, θ₀)) + L p₀ (e (0, δθ)))

end CriticalEmbedding.NewBatch01
```

The explicit open set uses the domain of the single material trivialization. At a chosen angle its reference operator acts from the actual covector space to the actual central shape kernel. The residual therefore takes values in `M₀.ker →L[ℝ] M₀.rangeᗮ`. The finite dimension of this pair comes from the hypotheses on `V` and `S`. Materials may range in any real normed vector space. The angular parameter space only needs the normed-space structure and the given equivalence. The statement includes zero-dimensional angular models and zero-dimensional reference blocks whenever the stated identifications exist. Membership of (p₀) in the open chart gives the ordinary ambient `fderiv` at the marked material.

## Dependency graph

| Step | Inputs and exact existing producer | Result used by the next step |
|---|---|---|
| 1. Fix the physical family once | `exists_smooth_central_kernel_mixedStress_family j B p₀ hO hp₀ hB honto` | Return the very same `c,L` and all six AH30 properties. The choice precedes both `e` and `θ₀`. |
| 2. Form the moving pencil | Pull `L` back by `Prod.fst`. Compose the affine map `w ↦ (1,w.2)` with `e`. Apply Mathlib `ContDiffOn.clm_apply`. | Joint smoothness of the literal `M` on `c.domain ×ˢ univ`. |
| 3. Form the open pivot set | `rankQBlockA_contDiff M₀`, `ContinuousLinearMap.isOpen_setOfPred_isInvertible`, then `ContinuousOn.isOpen_inter_preimage` on the open product from step 2. For center membership use `c.center_mem`, `rankQBlockA_self` and the identity equivalence on `M₀.range`. | The full stated intersection is open and contains the given mark. This argument uses continuity of `M` on the product only. |
| 4. Differentiate the physical evaluation | At the center, compose `L` with `hasFDerivAt_fst`. Pair the constant first component with `hasFDerivAt_snd` and compose with `e.toContinuousLinearMap.hasFDerivAt`. Use `HasFDerivAt.clm_apply` on these two differentials. | The complete derivative acts on `(δp,δθ)` by `L p₀ (e (0,δθ)) + ((fderiv ℝ L p₀) δp) (e (1,θ₀))`. Addition commutes in the operator space. |
| 5. Apply the actual Schur differential | At `w∈Ω`, apply `rankQSchur_contDiffAt M₀ (M w) hw.2` and step 2. At the mark, compose `rankQSchur_hasFDerivAt_self M₀` with step 4. | The literal fixed-reference residual is smooth on the stated open set and its **full** ordinary Fréchet derivative has the requested two-term value. Every direction of the product has the displayed form. |

## Ownership and duplicate review

The all-pages Issue 1 read returned 452 comments through `7446534808`. Recent entries include the AH30 family claim `7446197027`, AH31’s Gram radial inverse claim `7446315803` and B09’s native material-metric claim `7446534808`. A read of the public main ref during this review returned `7feced08c68e50c63f8d924df8c46480442fe0b4`. Root must re-read the advancing issue and main before registration.

Original #6’s published blueprint assigns `P01.01.b` the physical corank and angular normal formula. `P04.02.c` continues the data-dependent groups, `P04.03.b` selects the real ordinary opening with continued root, and `P05.02.d` controls the signed ordinary root under perturbation. These constructions remain with their registered owners. The separate upstream material map, any high or ordinary mark, and its actual angular transversality must still be supplied for downstream geometric work. A transverse space of ambient operators alone gives no transversality of legal angular perturbations.

The existing `actual_pencil_schur_data` takes an affine variation `B + D x` of one fixed operator. `fderiv_coordinatePencilOperator` takes one fixed angle and differentiates a frame reading. `rankQSchur_hasFDerivAt_self` differentiates the ambient operator residual. The finite-dimensional source and package review located no existing public theorem giving the joint formula for AH30’s moving kernel pencil, with its named full material/angle guard and unchanged kernel witnesses. The candidates for pure-angle derivatives, rank comparisons and ordinary roots are already documented by their producers. The only planned new output here is their low-level moving-family differential and smooth domain. Source references are confined to the published tree, pinned dependencies and AH30’s frozen author result.

## Source identities read

| Source | Git blob |
|---|---|
| AH30 `MovingPencil/Family.lean`, author receipt `7c982f6d62071b6d90b4846b13b06fa0b18757a74e5c5431b9d023a09bef4e81` | `c2d91bb78703993d043bb0a6fa49e3595757a9ca` |
| PC1 `Continuation/PencilSchurBlock.lean` | `520fb3027630c6a309309be178dd6fb69904c5bb` |
| Phase1 `CoordinatePencil.lean` | `8ffd33470106d253cfb7f9b9bbbc8385c2cda119` |
| Original signed-pencil `PROOF_BLUEPRINT.md` | `59332a953d3320deb921f4e890d99cf8985f8fcd` |
| Upgrade `RankQSchur.lean` at package `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | `e391ae109b2133f9e20354cb6991393d1b5a10a9` |
| Upgrade `RankQSchurDifferential.lean` at the same pin | `7279736f1729b4392afb2bb94b540fcb339db6d4` |
| Upgrade `RankQLegalSchurDerivative.lean` at the same pin | `0face82e22baafbf5de864c5aacfc40252882f7f` |
| Mathlib `Analysis/Calculus/FDeriv/CompCLM.lean` at package `56a005855ea17e0b0958f73ec801ae140b0a1679` | `6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0` |
| Mathlib `Analysis/Calculus/FDeriv/Prod.lean` at the same pin | `ca6c9ca11a73874b92fc7b30708b6af1fafb3c61` |
| Mathlib `Analysis/Calculus/ContDiff/Comp.lean` at the same pin | `e6c0c59e63096669d9f85c48ec8e52c43624d987` |
| Mathlib `Topology/ContinuousOn.lean` at the same pin | `ae9b1fed563406afd23816912be75531ecd8eb6a` |

This planning record precedes production, compilation, claim and independent proof verification.

The initial plan was written to `MovingPencil/SchurTransportDAG.md` with SHA256 `0c451ab75480d59592cb96af161facde87dab97350b8ea50ea04d3a850ba5ad5`. It moved before registration to isolate the frozen AH30 packet. The proposed production path was the only change to the original plan body.
