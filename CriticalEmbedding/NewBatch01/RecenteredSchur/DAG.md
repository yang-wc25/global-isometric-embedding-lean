# Recentered Schur equations on one physical angular neighborhood

Phase 1 plan for a separately importable producer. The production path is
`CriticalEmbedding/NewBatch01/RecenteredSchur/Physical.lean`, with module name
`CriticalEmbedding.NewBatch01.RecenteredSchur.Physical`. Production starts
after AH36's public readback and registration of this node following a fresh
main and Issue 1 review.

## Proposed declaration

The proposed namespace is `CriticalEmbedding.NewBatch01`, with `GlobalEmbedding.Paper`, `GlobalEmbedding.Upgrade`, `CriticalEmbedding.Phase1`, `Module`, `Set`, `Filter` and `Topology` open. The physical shape is called `C` in this declaration.

```lean
theorem exists_mixedStress_recentered_schur_neighborhood
    {V S Y E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j C (e (1, 0)))).comp
        (mixedStressRieszPencil j C))) :
    let A := fun θ : E => mixedStressRieszPencil j C (e (1, θ))
    let κ := fun θ : E => finrank ℝ (mixedStressPencil j C (e (1, θ))).ker
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ ∀ θ ∈ U,
      let Rθ := fun y : E => rankQSchur (A θ) (A y)
      Function.Surjective (fderiv ℝ Rθ θ) ∧
        ∀ᶠ y in 𝓝 θ, (Rθ y = 0 ↔ κ y = κ θ)
```

The input `hn` describes the full physical covector directions at the given high angle. The common neighborhood precedes the choice of the new angular anchor. Each anchor has its own residual space `(A θ).ker →L[ℝ] (A θ).rangeᗮ` and its own neighborhood for the last equivalence. The claim does not require that one lower-rank pivot work across all of `U`.

## Derivation and direct dependencies

1. Set `L₀ := mixedStressRieszPencil j C`, `H := A 0`, and `Dθ := (L₀.comp e.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ E)`. Then `A y = H + Dθ y`. The physical radial value of `(rankQNormalBlock H).comp L₀` is zero by `rankQBlockD_self H`. Applying `surjective_affine_tangent_of_radial_zero` to `hn` gives `Surjective ((rankQNormalBlock H).comp Dθ)`.
2. At `H`, `rankQSchur_fderiv_self` identifies the previous map with the high Schur derivative composed with the same `Dθ`. The target of this composite is finite dimensional because its domain-kernel is a subspace of `StrongDual ℝ V` and its normal space is a subspace of `C.ker`. Use `CriticalEmbedding.Stress.isOpen_surjective_finite_target` and `rankQSchur_continuousAt_fderiv H` followed by continuous precomposition by `Dθ`. Pull this neighborhood and `rankQBlockA_eventually_isInvertible H` back along the affine map `A` and choose their open subneighborhood at zero. This produces the same `U` for every choice of anchor.
3. At `θ ∈ U`, the two premises of AH36 hold for `H,A θ,Dθ`. Its conclusion gives `Surjective ((rankQNormalBlock (A θ)).comp Dθ)`. At the actual `θ`, the derivative of `A` is `Dθ`. Compose with `rankQSchur_hasFDerivAt_self (A θ)` to identify this composite with `fderiv ℝ Rθ θ`.
4. In the neighborhood of this particular `θ`, the pivot referenced to `A θ` is invertible by `rankQBlockA_eventually_isInvertible (A θ)` and continuity of `A`. Use `rankQSchur_eq_zero_iff_rank` there. Rank–nullity for `A y` and `A θ` on their common source and `mixedStressRieszPencil_ker` on each physical covector give precisely `κ y = κ θ`. This last clause is a direct application of the published rank identity.

The physical pencil, radial-direction lemma, and open-surjectivity imports are respectively `CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil` (it imports `ProjectivePencil`) and `CriticalEmbedding.Stress.KernelSurjectivityPersistence`. The prospective AH36 dependency is `CriticalEmbedding.NewBatch01.SchurNormalTransport.Transport`. The package pin is `globalEmbedding@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. Its `Upgrade.RankQSchurRank` and `Upgrade.RankQSchurDifferential` supply the pivot, differential and rank identities.

## Applying the result to one elected mark

| AH29 input | Producer and identification on the same mark |
| --- | --- |
| Moving operator and equation | Give the physical field `B : D → S →L[ℝ] Y`, `p₀ ∈ O_B` with `O_B` open, `ContDiffOn ℝ ∞ B O_B` and `Surjective (B p₀)`. AH32 `exists_central_kernel_mixedStress_joint_schur_data` produces one fiber chart `c` and one `L` with `L p₀ = mixedStressRieszPencil j (B p₀)` and pointwise physical kernel equality on `c.domain`. Use `C := B p₀` throughout the proposed lemma and AH13. |
| Elected mark in a common neighborhood | The original producer supplies `4 ≤ r`, the high physical corank `r`, `hn`, and `finrank ℝ S = finrank ℝ Y + finrank ℝ V`. AH13 `exists_immersed_physical_mixed_stress_host_estimates` produces `d,U_H`. Supply the **specified** ordinary angle `θ⋆ ∈ U_H ∩ U`, with `finrank ℝ (mixedStressPencil j (B p₀) (e (1,θ⋆))).ker = 2`. AH13 can then produce the chart at that angle. Its separate ordinary closure statement supplies no identity with a specified elected point or frame. |
| Reference parametrization, readout and inverse germ | Put `Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)`. For the chosen `θ⋆`, AH13 returns one `H : OpenPartialHomeomorph Z {θ : E // κ θ = 2}`, `Ψ : E → Z`, `z₀ ∈ H.source`, and `δ₀ > 0`. Put `σ₀ z := (H z).val`. Then `σ₀ z₀ = θ⋆`. The regularity clause of that same `H` at `z₀` supplies both `AnalyticAt ℝ σ₀ z₀` and `AnalyticAt ℝ Ψ (σ₀ z₀)`, as well as `Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id`. |
| Joint residual, smoothness and vertical surjectivity | Take the entry `e,θ⋆` of the already chosen AH32 witnesses. Put `M(p,θ) := L p (e (1,θ))`, `C⋆ := M(p₀,θ⋆)`, `F := C⋆.ker →L[ℝ] C⋆.rangeᗮ`, and `R(p,θ) := rankQSchur C⋆ (M(p,θ))`. AH32 supplies `Ω` open, `(p₀,σ₀ z₀) ∈ Ω` and `ContDiffOn ℝ ∞ R Ω`. Rewriting the actual reference fiber by the equality for `L p₀` makes `R(p₀,·)` the recentered residual of the proposed lemma. This gives AH29's `Surjective (fderiv ℝ (fun θ => R(p₀,θ)) (σ₀ z₀))`. The ordinary anchor determines the residual's dependent codomain. Rewrite the reference-fiber equality in this dependent type as well. |
| Zero germ of the original branch | Use continuity of `σ₀` at `z₀` and `σ₀ z₀ = θ⋆` to pull back the candidate's equality-of-coranks equivalence. The actual subtype field `(H z).property` supplies `κ (σ₀ z) = 2`, and the elected point has `κ θ⋆ = 2`. Thus `(fun z => R(p₀,σ₀ z)) =ᶠ[𝓝 z₀] 0`. The old high Schur block typically has positive rank `r-2` at this point. |
| Reference quadratic germs on an open set | Use `Bz := Metric.ball z₀ δ₀`. For a normalized affine form `q`, put `Q := q.comp e.symm.toLinearMap`. Then `Q.comp e.toLinearMap = q`. AH13's positive directional floor holds on `Metric.closedBall z₀ δ₀` for this same chart, so it applies at every point of `Bz`. Use `original_quadratic_germ_of_unit_directional_jets` to obtain AH29's `∀ q ≠ 0, ∀ z ∈ Bz, ¬ (fun y => q (1,σ₀ y)) =ᶠ[𝓝 z] 0`. The same pullback appears in the published `HostRefinements/MixedStressSublevel.lean`. |
| Dimension and model instances | AH13 gives `finrank ℝ Z + 5 = finrank ℝ V`. The input shape is onto and square after fixing its kernel, hence `C⋆` is square. Rank–nullity, `C⋆.range.finrank_add_finrank_orthogonal` and the actual corank two give `finrank ℝ C⋆.ker = 2` and `finrank ℝ C⋆.rangeᗮ = 2`. `LinearMap.toContinuousLinearMap` and `Module.finrank_linearMap` then give `finrank ℝ F = 4`. Finite-dimensional duality, `e` and product dimension yield `finrank ℝ E = finrank ℝ F + finrank ℝ Z`. Use `ordinary_pivot_model_nontrivial hr` for `Z` and its Borel measurable structure. AH29 also requires `CompleteSpace D`. |
| Native metric and original moving kernels | Give AH29 the prescribed metric `g`, the marking map `x : D → M` smooth on an open set containing `p₀`, and the same `j,B p₀,e`. It selects `ψ,Uψ,W,X,V₀,K` and the normalized raw and radial estimates. Then AH33 `tangent_cometric_on_moving_kernel_chart` uses `c,L,ψ,g,x,e` as selected and gives the true normalized and unnormalized kernels for `B p` on `((Uψ ∩ c.domain) ∩ P') ×ˢ W`. AH29's bounds continue to hold on each compact material set contained in the intersection of this new material guard and `V₀`. |

## Ownership and publishing scope

The additional output of steps 1–3 is the common high neighborhood and the true restricted derivative at each subsequently chosen anchor. Step 4 accounts for the ordinary reference zero germ with the published rank identity. The original opening producer needs the common neighborhood before selecting its ordinary parameter. The planned `NativeOrdinaryFamily` consumer needs the restricted derivative and the local zero-set equivalence at that same selected parameter. The project will expose the stated public theorem in `RecenteredSchur.Physical` for both consumers.

The original SignedPencils blueprint allocates P04.02.c to group election and continuation, P04.03.b to the signed opening with specified left and right frames, P05.01.a to the four-pivot ordinary chart, and P05.02.d to the common physical low-jet neighborhood with signs, speeds and endpoints. Its public `P04.exists_smooth_schur_family_lift` realizes prescribed Schur values. Original comment `7441845156` reserves the same-frame opening and explicitly preserves B01's generic ordinary host. In the proposed use these owners supply the high geometric data and place their elected ordinary mark in the indicated open set. An existential point obtained merely from ordinary closure cannot serve as that mark.

## Source evidence

The main revision inspected was `746db21536118418e2227da96600942a32145377`. The Issue 1 read reached 482 comments through `7447392471`. The AH36 registration is `7447379886`. Its production module and AH33's production module both returned public 404 at this revision. The inspected local AH33 source has matching frozen Git blob `8717b88188ea7e229ed2067fed0105ba8677ab53`. AH33 is a later consumer in this application. The proposed theorem itself depends on AH36 publication. No original-owner private theorem occurs in the derivation.

| Public source at the inspected revision | Git blob |
| --- | --- |
| AH13 `ImmersedPencils/MixedStress.lean` | `2d91966d7da24f381206be4fab73c52b37342730` |
| AH29 `NativeRadialSublevel/Reference.lean` | `b51462fcc9d3a1578d0265def4c096f47bead41e` |
| AH32 `MovingSchur/Transport.lean` | `bff9fc7e556cd813e5d49913442c70f8398b6e60` |
| `Continuation/ProjectivePencil.lean` | `87ee75fd60817d830ffd9b312eb66f101a94a7ae` |
| `Continuation/PhysicalPencil.lean` | `2d9bb07c1d77c1c5a618f1af993ea20fecd93c24` |
| `HostRefinements/MixedStressSublevel.lean` | `b3862d38f5c66d93a3ab4efc6dfebca8feb594ce` |
| `HostRefinements/QuadraticNormalization.lean` | `e200c136ec0f7cb6410ce63351e8cdfb1f60aeea` |
| `ActualHosts/UnitJetMenu.lean` | `6cfc8e7651a56cd1849807d06dabe51f806be2bb` |
| `Stress/KernelSurjectivityPersistence.lean` | `e5e1f814fedc447814ceffac47632d0bdd76d91a` |
| `SignedPencils/PROOF_BLUEPRINT.md` | `59332a953d3320deb921f4e890d99cf8985f8fcd` |
