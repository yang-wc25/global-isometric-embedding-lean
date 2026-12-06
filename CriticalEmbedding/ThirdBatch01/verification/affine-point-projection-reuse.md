# A1 · Fixed-coordinate witnesses under affine projection

Phase-one source review at target commit `4b73dcd08df979cb08af9625b98fbb4228c97cd0`, covering Issue #1 through comment 7467198964. The frozen 960-byte file `intake/AffinePointProjectionHead.lean.txt` names `CriticalEmbedding.ThirdBatch01.pointToPoint_mem_comap_rename_image_iff`. Its three public imports are Nullstellensatz, prime-spectrum Jacobson spaces and prime-spectrum constructible sets. This review ran zero Lean or Lake commands and supplies no proof body.

For finite coordinate sets I and J, an algebraically closed field K, a constructible subset S of Spec K[I ⊕ J], and a fixed x : I → K, the proposed equivalence reads membership of the point of x in the spectral image as existence of y : J → K with the point of (x,y) in S. The recovered coordinates take values in K. The manuscript applies the result with K = ℂ. Over ℝ, the nonempty spectrum defined by Y²+1=0 has no ℝ-valued witness, even with empty base coordinates.

## Fixed dependency

The workspace manifest pins leanprover-community/mathlib4 at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The shared checkout's HEAD and the byte-derived Git blobs of the sources below match that revision. Its LICENSE is Apache-2.0, Git blob `8dada3edaf50dbc082c9a125058f25def75e625a`. The planned reuse imports its declarations. [Fixed Mathlib tree and license](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)

| Mathlib source relative to Mathlib/ | Declaration and use |
|---|---|
| RingTheory/Spectrum/Prime/ConstructibleSet.lean, lines 61, 93, 117 | `PrimeSpectrum.BasicConstructibleSetData.toSet` is V(g₁,…,gₙ) ∖ V(f). `PrimeSpectrum.ConstructibleSetData.toSet` forms the finite union. `PrimeSpectrum.exists_constructibleSetData_iff` supplies such a presentation for the given S. |
| RingTheory/Jacobson/Ring.lean, line 576, and RingTheory/Spectrum/Prime/Jacobson.lean, line 49 | The finite-variable polynomial ring over K is Jacobson. Its prime spectrum carries `JacobsonSpace`. |
| Topology/JacobsonSpace.lean, line 105 | `nonempty_inter_closedPoints` extracts an ambient closed point from a nonempty locally closed subset. Use a basic piece intersected with the fiber over the singleton of the given x. |
| RingTheory/Spectrum/Prime/Topology.lean, line 174 | `PrimeSpectrum.isClosed_singleton_iff_isMaximal` converts between closed points and maximal ideals. At x the evaluation ideal is maximal over K itself. |
| RingTheory/Nullstellensatz.lean, lines 100, 108, 125, 151 | `MvPolynomial.mem_vanishingIdeal_singleton_iff` tests evaluation. `MvPolynomial.pointToPoint` packages the ideal of a tuple. `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal` realizes the recovered maximal ideal by a tuple in K. |
| Algebra/MvPolynomial/Rename.lean, line 250 | `MvPolynomial.aeval_rename` identifies evaluation after renaming with evaluation on the restricted tuple. Testing Xᵢ − C(xᵢ) recovers each fixed coordinate. |
| Algebra/MvPolynomial/Comap.lean, line 85, and RingTheory/Spectrum/Prime/Chevalley.lean, line 39 | `MvPolynomial.comap_rename` forgets coordinates of a supplied tuple. `PrimeSpectrum.isConstructible_comap_image` gives constructibility of a spectral image under a finitely presented map. Neither conclusion extracts a witness over x. Chevalley is a downstream tool. |

## Consumer and ownership

The original Coefficients blueprint uses constructible images and fiber dimension in C02.4 and C04.2. A1 supplies the point interpretation when a spectral projection is applied to complex polynomial data. Original C04 retains the actual register graph, elimination, dimension bounds, real-locus descent and common election. A merely smooth matrix family does not supply polynomial data. [Coefficients blueprint](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4b73dcd08df979cb08af9625b98fbb4228c97cd0/CriticalEmbedding/Coefficients/BLUEPRINT.md#L192) · [R6 algebraic handoff](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462361183)

ThirdBatch06 NI1 uses split variables for A and Λ. Its published plan identifies membership for an already supplied pair with Λ ≠ 0 and simultaneous cubic vanishing. A1 can supply such a pair over the fixed first coordinates. NI1's canonical production file was absent at the review commit. Its proof, the moving frames and the actual geometric projection and election remain with their original owners. [NI1 scope](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464821985)
