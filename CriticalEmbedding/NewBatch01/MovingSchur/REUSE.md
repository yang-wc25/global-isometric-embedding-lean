# AH32 same-family differential

`exists_central_kernel_mixedStress_joint_schur_data` calls AH30 once. The same kernel chart and pulled-back physical pencil are returned for all angular identifications and central angles. The theorem preserves AH30’s central inclusion, central orthogonal projection, physical Riesz identity, full operator smoothness, and the physical right-kernel identities for every material and angle on the chart.

For any such angular chart the evaluated operator is the literal evaluation `M (p,θ) = L p (e (1,θ))`. Its reference is the actual operator `M (p₀,θ₀)`. Relative continuity on `c.domain ×ˢ univ` and openness of the invertible operators give openness of the entire specified intersection. The central block equals the identity on the reference range. Upgrade’s `rankQSchur_contDiffAt` then gives joint smoothness of the residual.

The Mathlib differentiation rule `HasFDerivAt.clm_apply` gives the two derivatives of the evaluated operator. The first differentiates the material family at the unchanged covector, the second evaluates the unchanged central pencil at `e (0,δθ)`. Composing with `rankQSchur_hasFDerivAt_self` gives the full Fréchet derivative. The only commutation in the final identity swaps the two summands in the vector space of operators.

| Direct dependency | Verified source | Selected object |
|---|---|---|
| AH30 `MovingPencil/Family.lean` | Git blob `c2d91bb78703993d043bb0a6fa49e3595757a9ca`, author receipt `7c982f6d62071b6d90b4846b13b06fa0b18757a74e5c5431b9d023a09bef4e81` | SHA256 `a4504545395234981cae00df62b35aa9542d59839759d418777ebc8ea1e7a6b4` |
| Upgrade `RankQSchurDifferential.lean` | Git blob `7279736f1729b4392afb2bb94b540fcb339db6d4` at globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` | SHA256 `d5af61d862a6a6164015446c537d473f8189922126107b69f70ee397dce36fe4` |

The input manifest carries the AH30 parent intake, author and independent receipt identities, the pinned Mathlib and globalEmbedding identities, and every selected project artifact digest. The formal geometry begins with a prescribed smooth row family that is onto at its center. Selecting geometric marks, proving transversality in the allowed angular directions and controlling a signed ordinary opening remain with the original theorem producers.
