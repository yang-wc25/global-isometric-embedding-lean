# Fixed-material readings on the lifted Schur frames

At a fixed material point, the position and covector matrices can be written directly in terms of the actual shape, its material derivative, the angular covector, and the two lifted frames. Existing Phase 1 results identify the covector formula with the true differentiated reading. What remains for a physical spectral window is to specialize the opening to the same pencil and identify its reference matrices with those used for the crossing election. [Earlier handoff](PHYSICAL_FAMILY_HANDOFF.md) · [Manuscript, lines 1927–1957](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1927)

## Public dependencies and original working-tree evidence

The public trees at `f955d3cdaa5814fb0934e9c317f795b9ea9327d6` and `fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67` were untruncated, with 6,894 and 7,027 entries respectively. The following Git blobs are from the second revision. [Pinned tree](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/fc1d8b4a771cf46c84bb29d8101ff95bddcf4d67/CriticalEmbedding)

| Public file | Git blob | Reusable result |
| --- | --- | --- |
| [PhysicalPencil.lean](../NewBatch01/Continuation/PhysicalPencil.lean) | `2d9bb07c1d77c1c5a618f1af993ea20fecd93c24` | `mixedStressRieszPencil` bundles the angular family, and `mixedStressRieszPencil_ker` identifies its right kernel. |
| [PencilSchurBlock.lean](../NewBatch01/Continuation/PencilSchurBlock.lean) | `520fb3027630c6a309309be178dd6fb69904c5bb` | `actual_pencil_schur_data` gives the centered Schur value, analyticity and differential for the specified affine operator pencil. Surjectivity of that differential is a separate geometric input. |
| [CovectorReading.lean](../Foundations/Phase1/CovectorReading.lean) | `6f5d00a3c394b6027aa49473654f7ea372383875` | `metricRowCoefficient H B l` is definitionally `l.comp (metricRowRightInverse H B)`. |
| [WeightedPhysicalReading.lean](../Foundations/Phase1/WeightedPhysicalReading.lean) | `4cc1b2894d95a495adfc2bb0dfd855fe1091189c` | `mixedStressCovector_coefficient_iff` characterizes the coefficient, and `metricRowCoefficient_mixedStress_derivative` gives the physical material derivative. |
| [StressPhysicalReading.lean](../Foundations/Phase1/StressPhysicalReading.lean) | `c856a7ab8db0a464cb85e493490dd95a8aaccf6a` | `stressPhysicalCoefficient_iff` and `stressPhysicalCoefficient_derivative` specialize to the prescribed metric on the tangent fiber. `stressPhysicalLift` is continuous linear in the right kernel vector for fixed shape and angle. |
| [CoordinatePencil.lean](../Foundations/Phase1/CoordinatePencil.lean) | `8ffd33470106d253cfb7f9b9bbbc8385c2cda119` | `KernelAtlasChart.coordinatePencil_ker` and `coordinatePencil_derivative_reading` identify the right kernel and the material derivative in one actual kernel chart. |
| [KernelUniform.lean](../Foundations/Phase1/KernelUniform.lean) | `3f73c92c84a10c40b4ab5d5e568540cd751d93ec` | `contMDiffOn_metricRowRightInverse` gives the smooth right inverse for a varying smooth positive metric and a varying smooth surjective shape on their stated domain. |
| [PhysicalLeftRestriction.lean](PhysicalLeftRestriction.lean) | `b69aec951e8996ba69958e64cc9e2694ff6f6b42` | `physicalRightColumns_restrictPhysicalLeftPair` commutes right complexification with restriction to the same two real left vectors. |

The following six files were inspected in the original team's `CriticalEmbedding/SignedPencils/P04/` working tree. All six were absent from both public trees, as were `CrossingOpeningFamily`, `ElectedOrdinaryOpening`, `MarkedSchurFrame`, `OpenedCompatibility` and `OpenedRightFrame`. The log entries below are the original team's existing records for the inspected source SHA-256, under `SignedPencils/logs/continuation-2026-12-05/attempts/`.

| Working-tree file | Inspected SHA-256 | Owner log and mathematical content |
| --- | --- | --- |
| `SchurDualCoordinates.lean` | `278a40bb35f3f5d8f51b81fcd954aecaaf7452ca99559fe86fd2d1b38a076c3f` | `20261205T174600.139652Z-SchurDualCoordinates.log`, exit 0. `schur_dual_coordinates_kernels` identifies the right kernel, left annihilator and bidual evaluation in one coordinate matrix. |
| `SchurFrameLifts.lean` | `c139aaad60781cf48a2b7aadcb89ee27cb7b6c7614ebf52bd39d54819760c676` | `20261205T175107.446123Z-SchurFrameLifts.log`, exit 0. `schur_left_lift_characterization` gives the left lift on the complement and recovers every full annihilator from its restriction. |
| `PrescribedOpening.lean` | `ac36ebc09b6d173dd00f87f9adf3163db78e60c74fd04cd9e719f8111b23dc6a` | `20261205T174312.163689Z-PrescribedOpening.log`, exit 0. `exists_block_with_kernels`, `exists_crossing_shear` and `scaled_block_kernels` prescribe the kernel planes. |
| `OpeningVelocity.lean` | `003f5a0e9ec00303ce3f46462e3273a893a4f92400c719a18b070dd496b2cdc0` | `20261205T175003.749829Z-OpeningVelocity.log`, exit 0. `opening_angular_velocity_ne_zero` derives nonzero angular velocity from the actual scalar reading $-ut$ away from $u=0$. |
| `OperatorOpeningFrames.lean` | `adba46a6685f5a452829df36543db23e1a95060f055b1715b87b57ca2f32a190` | Source inspected. `lift_elected_operator_frames` constructs smooth full-operator right and left lifts. A matching owner compilation log was unavailable in the inspected records. |
| `ElectedOperatorOpening.lean` | `6dac3a3f68ea6d5d8e8635ed43991a60d68c97234f44453ba3fc174b3baf6272` | Source inspected. `exists_elected_full_operator_opening` puts both lifts on the same angular opening. A matching owner compilation log was unavailable in the inspected records. |

## Which operator is being opened

Let $m$ be a fixed material point in a real material chart with tangent model $V$. Use $S$ for the finite-dimensional stress model and $N$ for the row target. The Hilbert realizations of $S,N$ permit the public B01 Riesz pencil. The prescribed stress metric used for the row inverse enters explicitly through `Hmetric`.

| Symbol | Lean type or definition | Role |
| --- | --- | --- |
| `j` | `S ≃ₗ[ℝ] SymmetricSquare V` | Identifies actual stresses with contravariant symmetric tensors. |
| `Bhat` | `S →L[ℝ] N` | Value at $m$ of the complete divided shape family $\widehat B$. Its physical coefficient uses surjectivity. |
| `Dshape` | `V →L[ℝ] S →L[ℝ] N` | The actual material derivative `fderiv ℝ Bfamily m` in this chart. |
| `Hmetric` | `S ≃L[ℝ] StrongDual ℝ S` | Positive stress metric at $m$. H15's complex Gaussian Hessian is constructed downstream. |
| `K` | `Bhat.ker` | Fixed space of physical stresses at $m$. |
| `ξchart`, `ψ` | `E → StrongDual ℝ V`, `ℝ × ℝ → E` | The actual angular chart and the one opening returned by the original owner. Write `ξ p = ξchart (ψ p)`. An affine chart can be written `ξchart x = e (1,x)`. |
| `Cang`, `Bref` | `E → StrongDual ℝ V →L[ℝ] K`, `StrongDual ℝ V →L[ℝ] K` | `Cang x = mixedStressRieszPencil j Bhat (ξchart x)` and `Bref = Cang 0`. These instantiate the original opening's `C` and `B`. |
| `r p ν` | `StrongDual ℝ V` | `rankQKernelGraph Bref (Cang (ψ p)) (b ν)`, for `b : Fin 2 → Bref.ker`. |
| `λ p h` | `StrongDual ℝ K` | `(electedSchurRows a c₀ c₁ p.2 h).comp (schurTargetReduction Bref (Cang (ψ p)))` for the same opening and ordered left frame. |

With $\mathcal R=\operatorname{toDual}_{\mathbb R,K}$, take $Q_h(p)$ to be the inclusion in $S$ of $\mathcal R^{-1}(\lambda_h(p))$. For a right covector $\beta$ the identity
$$
  \lambda_h(p)\bigl(C_{\rm ang}(\psi(p))\,\beta\bigr)
  =\operatorname{mixedStressCovector}(j,\xi(p),\beta)\bigl(Q_h(p)\bigr)
$$
follows by unfolding the Riesz pencil, applying `InnerProductSpace.toDual_symm_apply` in both slots, and using `real_inner_comm`. The original `schur_dual_coordinates_kernels` proves evaluation in the coordinate bidual. The specialized Riesz equality displayed here still needs this short calculation. For the right vector, `mixedStressRieszPencil_ker` and `normedMixedStressPencil_eq_mixedStressPencil` already identify the physical right-null condition required by Phase 1.

## The four readings and their derivative identity

Write $A=\operatorname{contractionKernelCovectorOperator}(j)$, let $e_i$ be a material basis and let $\pi_i$ be its dual coordinate. For $\nu,h\in\{0,1\}$ set
$$
 X_\nu(p)_{ih}=\pi_i\bigl(A(r_\nu(p))\,Q_h(p)\bigr),\qquad
 F_\nu(p)_{ih}=
 \operatorname{metricRowCoefficient}\bigl(H_{\rm metric},\widehat B(m),
       \xi(p)\circ A(r_\nu(p))\bigr)
       \bigl((D_{e_i}\widehat B)_m Q_h(p)\bigr).
$$
The row coefficient is itself in `StrongDual ℝ N`, so its evaluation gives the required real scalar directly.

For the physical identity, fix the angular parameter while differentiating in the material direction. `KernelAtlasChart.coordinatePencil_derivative_reading` takes a kernel chart `c : KernelAtlasChart Bfamily Wframe i`, `m ∈ c.domain`, `DifferentiableAt ℝ Bfamily m`, surjectivity at $m$, a positive `Hmetric`, a right-null $r_\nu(p)$ for the same coordinate pencil at $m$, a direction $e_i$, and `u : Wframe`. Choose `u` with `c.inclusion m u = Q_h(p)` via the chart's fiber equivalence. The theorem identifies $F_\nu(p)_{ih}$ with the negative material derivative of the coordinate pencil evaluated at that right covector and frame vector. Equivalently, `metricRowCoefficient_mixedStress_derivative` takes a differentiable material stress section through $Q_h(p)$ with a local kernel equation. Its conclusion is the same physical reading. A derivative of the angular map $\psi$ does not enter these formulas.

At fixed $m$, the row inverse and $D\widehat B(m)$ are constants as the opening varies. Smoothness of all four matrices follows from joint smoothness of $\xi,r_\nu,\lambda_h$ and continuous-linear composition and evaluation. If the material point moves too, `contMDiffOn_metricRowRightInverse` provides the inverse's regularity under its metric and surjectivity hypotheses. Joint regularity of the material derivative in the chosen trivialization, and compatibility of the varying stress, angular and material coordinates, are then additional obligations.

## Draft signature for the fixed-material consumer

The signature below is a design for review. Its output spells out the four physical formulas. Positivity, surjectivity, nullity and the equality of `Dshape` with the material derivative are used in the preceding physical interpretation. The polynomial smoothness implication itself only uses the displayed data. The theorem has not been implemented or compiled.

```lean
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem eventually_contDiffAt_fixed_material_readings
    {P V S N ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype ι] [DecidableEq ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (ξ : P → StrongDual ℝ V) (r : P → Fin 2 → StrongDual ℝ V)
    (left : P → Fin 2 → StrongDual ℝ Bhat.ker) (p₀ : P)
    (hjoint : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ξ p ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) p) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) p) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (p : P) (h : Fin 2) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm (left p h) : Bhat.ker)
    let X (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => (e.coord i) (A (r p ν) (Q p h))
    let F (p : P) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => metricRowCoefficient Hmetric Bhat (mixedStressCovector j (ξ p) (r p ν))
        (Dshape (e i) (Q p h))
    ∀ᶠ p in 𝓝 p₀, ∀ ν : Fin 2, ContDiffAt ℝ ∞ (fun y => X y ν) p ∧
      ContDiffAt ℝ ∞ (fun y => F y ν) p
```

The matrix regularity can be checked entrywise using the fixed continuous map `(e.coord i).toContinuousLinearMap` and `ContDiffAt.clm_apply` and `ContDiffAt.clm_comp`. For H15, `Fintype.linearCombination_apply_single` recovers each evaluated matrix when the effective right-coefficient space is `Fin 2 → ℝ`.

## Central identification and remaining inputs

On the central slice, the original working-tree `schur_frame_lifts_at_reference` gives the kernel inclusion and the orthogonal target projection for `Bref`. The opening supplies `ψ (0,s) = 0`. Define the large reference tables by applying the four formulas to each reference row `(target.dualBasis k).toContinuousLinearMap.comp (schurTargetReduction Bref Bref)` and to the elected ordered right pair. Here `target` is the original basis of the orthogonal complement of `Bref.range`. The Riesz inverse, physical readings and left restriction are real-linear in the left row. Expanding the two elected coordinates therefore gives the two central real matrices for each reading. After right complexification, `physicalRightColumns_restrictPhysicalLeftPair` gives precisely $X_0 C_s,F_0 C_s$ for `C s := realPairColumns a (c₀ + s • c₁)`. The full central equality for a given external $X_0,F_0$ still needs proof that they are these reference tables in the same basis and order. The original working-tree files and the public R3 lemma provide the two ends of this calculation.

For the complete application the actual angular chart, its Schur transversality, the elected right sign, the rank and independence tests on these reference tables and the common frame certificate must be supplied for the same material data. The original team owns the opening and lifted frames. The fixed-material calculation above does not create a new opening or a moving-material family.

