# Connecting an elected physical ordinary mark to AH18 and AH19

The downstream declarations are
`CriticalEmbedding.NewBatch01.exists_reference_preserving_submersion_family`,
`exists_reference_preserving_quadratic_family`, and
`exists_reference_family_gram_unit_sublevel_guard`. The last two live in
the same namespace. The table distinguishes direct outputs of existing
declarations, deductions using those outputs, and physical inputs to be
supplied by the SignedPencils owner. It concerns one specific ordinary
angular mark at one reference material mark.

## The actual equation and its vertical derivative

Use D for the material parameter space, E for affine angular covectors,
Z for chart coordinates and x₀ = σ₀(z₀). At a fixed material mark the
literal reference pencil is `CriticalEmbedding.Phase1.mixedStressPencil j C`.
For a square operator with an inner-product target use
`CriticalEmbedding.NewBatch01.mixedStressRieszPencil j C`. Its value at
e(1,x) has exactly the original kernel by `mixedStressRieszPencil_ker`.
For a varying physical operator A(p,x), first express the operators in
fixed local source and target spaces. In particular the Riesz presentation
takes values in operators with target C.ker at a fixed C. A varying C
requires the physical local identification of these fibers.

At the **elected ordinary mark**, set B = A(p₀,x₀) and
F = (B.ker →L[ℝ] B.rangeᗮ). On the open pivot domain the equation is

```lean
R (p, x) = GlobalEmbedding.Upgrade.rankQSchur B (A (p, x))
```

The pinned base library gives the following exact interfaces.

| Question | Existing Lean interface and consequence |
| --- | --- |
| Where is the Schur pivot valid? | `rankQBlockA_self B` makes the reference pivot the identity. `ContinuousLinearMap.isOpen_setOfPred_isInvertible`, smoothness of `rankQBlockA`, and continuity of A give a neighborhood where the pivot is invertible. |
| Is this actual R smooth and zero at the mark? | `rankQSchur_contDiffAt B A₁ hPivot` or B01 `analyticAt_rankQSchur B A₁ hPivot` gives regularity on the pivot domain. Compose with the joint smoothness of the **supplied** A. `rankQSchur_self B` gives the zero at B. |
| What is the vertical derivative? | `rankQSchur_hasFDerivAt_self B` has derivative `rankQNormalBlock B`. Compose with the actual derivative of x ↦ A(p₀,x) using `HasFDerivAt.comp`, then take `.fderiv`. This yields dₓR = (rankQNormalBlock B).comp dₓA at x₀. For the exact recentered affine model B + packet(u), use `rankQSchur_hasFDerivAt_add_packet B packet` and `rankQSchur_fderiv_eq_normal_packet B packet` directly. |
| When is the residual zero? | `rankQSchur_eq_zero_iff_rank B A₁ hPivot` states R=0 iff finrank A₁.range = finrank B.range. With a common finite-dimensional source, rank–nullity converts this into equality of kernel dimensions. Since the elected B has kernel dimension two, this is exactly the ordinary corank-two predicate. `rankQSchurKernelEquiv` also identifies the kernels of the full operator and its Schur residual. |
| What makes dₓR onto? | `rankQNormalBlock_surjective B` and `rankQSchur_fderiv_self_surjective B` vary in the full space of operators. AH18 needs surjectivity of the restricted composite with the **allowed angular** dₓA. For a pencil linear in the covector, `surjective_affine_tangent_of_radial_zero` removes the radial direction once onto-ness of the actual full normal packet and its radial vanishing are established. The particular ordinary normal packet or a proof of surjectivity of its composite is a physical input. |

All `rankQ…` names in this table have namespace
`GlobalEmbedding.Upgrade`. The library pin is
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The relevant import
is `Upgrade.RankQLegalSchurDerivative`, including the Schur
differential and rank results. The angular radial-reduction lemma is in
B01's `Continuation.ProjectivePencil`.

There are two legitimate reference scales. At a marked high node of corank
r ≥ 4, `original_corank_two_iff_schur_rank` gives the ordinary condition
as **rank r−2** of the r-by-r coordinate residual. At a corank-two B,
`rankQSchur_eq_zero_iff_rank` instead supplies the **zero** residual
equation above. The former is the calculation behind the published
ordinary charts. To use the former coordinates directly as a zero equation
near their rank-(r−2) point, one would also need the complementary
two-by-two residual on an actual invertible minor there.
`CriticalEmbedding.Coefficients.Continuation.rectangularNormalChartSpec`
proves the residual and its full-matrix transversality on that pivot.
Composition with the physical variation requires the same allowed-direction
check.

## Inventory of the AH18/AH19 inputs

| Input | Existing producer, deduction or outstanding obligation |
| --- | --- |
| D, E, F, Z, p₀, x₀, z₀ | The physical owner selects p₀, the elected ordinary x₀, its local splittings, and the affine projective equivalence e. With its stated hC, dimension, reference high corank and normal packet inputs, `exists_immersed_physical_mixed_stress_host_estimates` supplies a host for every ordinary x₀ in its neighborhood. Its witnesses include H, Ψ, z₀, a positive-radius closed ball and H(z₀).val = x₀. The model is the full Z = RectPivotData (r−2) 2 2 × (Fin d → ℝ). The accumulation conclusion can locate ordinary points in neighborhoods. The required signed election and prescribed floor data at a particular physical point are separate inputs. |
| Instances for the spaces | AH18 needs D complete and E,F,Z finite-dimensional real normed spaces. AH19 needs Z nontrivial with its Borel measurable structure. For the actual pivot model, `ordinary_pivot_model_nontrivial` derives nontriviality from r ≥ 4 even when d = 0. The finite products of real coordinate functions have their usual Borel structures. AH19 uses the same finite-dimensional V and S and inner-product targets as the mixed pencil. |
| `σ₀`, `Ψ`, `hσ`, `hΨ`, `hleft` | Take σ₀(z) = (H z).val and the very same Ψ from `exists_immersed_physical_mixed_stress_host_estimates`. Its regularity clause at z₀ supplies both analytic germs, Ψ ∘ σ₀ =ᶠ id, the split derivative and injectivity. |
| `R`, `O`, `hbase`, `hR`, `honto` | Use the actual moving operator A in the fixed fiber coordinates and the Schur pivot described above. The SignedPencils construction must provide its joint smoothness on the material/angular data and the actual allowed-direction surjectivity at the chosen ordinary mark. The chain rule identifies the derivative used in `honto`. |
| `hroot` | On H.source the original pencil has corank two by the chart's target subtype. Stay in the invertible pivot by continuity of σ₀ and the pencil, identify the Riesz kernel using `mixedStressRieszPencil_ker`, and use `rankQSchur_eq_zero_iff_rank` and rank–nullity. This proves the **germ** R(p₀,σ₀(·))=0 once A(p₀,·) is identified with that same reference pencil. |
| `hdim` | For the ordinary square pencil and corank two, both B.ker and B.rangeᗮ have real dimension two, so the dimension of F is four. `exists_immersed_physical_mixed_stress_host_estimates` returns finrank Z + 5 = finrank V. The actual e : (ℝ × E) ≃L StrongDual ℝ V, finite-dimensional duality and the product dimension give finrank E = 4 + finrank Z. The free-coordinate number d is only one contribution to finrank Z. |
| `B`, `hB`, `hzB`, `hquad` in the quadratic theorem | Here the theorem argument B is an **open set in Z**. Take the interior open ball about the same z₀ from the host's positive-radius guard. For each affine-coordinate unit quadratic q, apply the existing physical jet floor to Q = q.comp e.symm.toLinearMap; Q.comp e.toLinearMap = q. The positive floor then gives the directional witness for B01 `original_quadratic_germ_of_unit_directional_jets`, at every point of the open ball. This gives every nonzero affine-coordinate q required by AH18b. The proof of `exists_physical_mixed_stress_host_jet_and_sublevel` contains this pullback step for an actual fixed host. |
| `j`, `C`, `e` | Supply the chosen physical symmetric-square identification, shape operator and affine angular coordinates. `mixedStressAngularPencil`, `mixedStressRieszPencil` and `mixedStressRieszPencil_ker` construct and identify the operator readings from them. AH19 uses these same fixed j,C for its final Gram rescaling identity. If the material application uses different j(p),C(p), its identification with the stated fixed model remains an application obligation. |
| `G`, `P`, `hP`, `hpP`, `hcoeff`, `hG` | Supply the physical Gram family G(p), its positive definiteness, and smoothness of its actual coefficient functional on an open material neighborhood P. `mixedStress_gram_family_contDiffOn` consumes these data; `mixedStress_gram_unit_readings` supplies shell and kernel identities. The AH19 theorem derives the product-domain coefficient regularity by composition with the material projection. Its hypotheses refer to the actual coefficient map of G in the specified e coordinates. |
| Nearby chart, common angular guard and quadratic bounds | AH18a uses `CriticalEmbedding.SignedPencils.P04.smoothNear_implicit_branch` with the genuine implicit-function inverse and uniqueness. AH18b transfers reference nonvanishing. AH19 applies AH18b once and then AH17 once to obtain the same ψ, one angular closed ball and the uniform-in-material, all-original-Q estimate for each compact parameter guard and model Haar measure. |

The original SignedPencils blueprint assigns election and continuation of
the actual Schur pivots, group frames and marked weak floors to
**P04.02.c** and **P04.03.b**. **P05.02.d** owns the common neighborhood
for the actual low material data together with signs, speeds and ratio
endpoints. P05.02.a concerns the Hessian of the physical determinant
at a transverse ordinary point. The AH18/AH19 interfaces deliver the
local chart/derivative and model-measure consequences conditional on the
listed physical data. Identification of a sampling law remains with its
original measure producer. This handoff records existing interfaces and
mathematical deductions. It adds no Lean declarations.

[Original ownership graph](../../SignedPencils/PROOF_BLUEPRINT.md) ·
[Physical pencil definition](../../Foundations/Phase1/PhysicalReading.lean) ·
[Coordinate Schur rank calculation](../Continuation/PencilSchurBlock.lean) ·
[Physical reference host](../ImmersedPencils/MixedStress.lean) ·
[Nonzero germ from normalized jets](../HostRefinements/QuadraticNormalization.lean)
