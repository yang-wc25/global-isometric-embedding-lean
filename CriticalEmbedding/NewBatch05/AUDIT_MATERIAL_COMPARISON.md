# Independent audit of the original material kernel comparison

This audit concerns the passage in TeX 1538–1546 from the full moving kernel to the pullback of the kernel fixed at one pulse and one angle. The independent reader imports four production modules. The three uses were specified before UT24's first successful compile in `MATERIAL_PACKET_PLAN.md`, SHA-256 `c76fdf1450d0ea6f9797d9d00e89afa076b16f2bf35d59657cf205116972c225`.

## Physical bundle and original parameter order

Over each material point $m$ the fixed kernel is the kernel of $L_0(m)=H((m,d_0),\theta_0)$. The moving kernel lies over $Z=(M\times I)\times\Theta$ in the total space of the original smooth onto row. Its final target over $Z$ is the pullback of the native material kernel. Each kernel carries the Euclidean-model smooth atlas built from that row. Its points are subtypes of the actual material fibers. Chart coordinates do not replace those vectors.

The uniform bound in UT22 and UT24 is $\dim G_M+\dim G_\Theta<\dim F-q$. It includes the angular model and excludes the interval dimension. It remains an explicit hypothesis for $q=0$. The pulse has the closed interval model with corners. The base and angle in these two producers have finite-dimensional boundaryless models, compactness and Hausdorff topology. Neither base is assumed connected or oriented. The angular mark is supplied. An empty material base introduces no distinguished material point.

UT21 compares the pullback of the native kernel formed on an intermediate base with the pullback of the material kernel along a composite. Its two evaluation formulas keep the same base point and underlying vector. UT22 applies the previously verified smooth held comparison once on the reordered cylinder and retains its chosen fiber equivalence. Composing with UT21 changes the target atlas and preserves the selected material vector. The given ambient metric is allowed independently of an existing fiber norm.

UT23 permutes the pulse and angle with independently supplied corner models, both in the ambient pullbacks and in the native kernel bundles. Forward and inverse maps keep the same vector. UT24 composes this change of order with the one UT22 comparison and with the inverse order change for the material target. It returns over the original base point. The only step allowed to change the fiber vector is the selected comparison itself. The two formulas use one linear equivalence and its actual inverse. The output supplies smoothness on total spaces; a separate Hom-section result belongs to a different scope.

## Producer source and object verification

The successful source hash in each original receipt agrees with the current source. The independently observed native closures comprise four UT21 declarations, one UT22 declaration, six UT23 declarations, and one UT24 declaration. All twelve producer results used only `propext`, `Classical.choice` and `Quot.sound`.

| Module | Strict receipt | Source SHA-256 | Imported object SHA-256 |
|---|---|---|---|
| IteratedMaterialKernelPullback | `IteratedMaterialKernelPullback-receipt-01.json` | `5ab31824971661c13d0efbe64c86ff26d957e60a7097e3336d0ad683d0e86364` | `146aedab290a5d9ae844159c4c53402d9bbc49b9a8ab7f4c41653c7efaba8b78` |
| FixedMaterialKernelComparison | `FixedMaterialKernelComparison-receipt-04.json` | `6a93cc3acdea687e4a643a2453c3a5c0df5e68f4459801486e13063f593dc460` | `c48d07fe1f345cbb05e0247f7c264c914a4525eddbc1b9aaeb4f932467028a8b` |
| MaterialOrderTransport | `material-order-06.json` | `062aaba023d67487a757bbe8711e82b8eb374e4f6537c64a2cff6c9471cbc488` | `40cc1142548281a2265794574ba09d7dd0d333372aaf170b720e0abedc1139ff` |
| OriginalMaterialKernelComparison | `original-material-03.json` | `5525b0b4e56625adbc1767d3855777edd27eee1e105aa906eb11f98c0eeaada5` | `9f4bfa973e72920ad54178f99a9909501fc5ce5ccdebe7ed0aed5452b8e50fd4` |

## Independent consumer checks

The first consumer reduces smoothness of a map into the pullback of the intermediate native kernel to two ordinary observations. Its final base point varies smoothly in the second source, and its physical vector varies smoothly in the original ambient total space over the material base. The reverse implication uses both observations. The test applies to arbitrary smooth base maps and an arbitrary charted parameter domain.

The second consumer compares two ambient points built through different routes. One route changes the order of the kernel point and forgets its membership proof. The other forgets the proof first and changes the order of the ambient point. Their equality is in the actual twice-pulled material ambient over the reordered base. The inverse square is in the original ambient. The proof uses the forward and inverse public evaluation formulas for both diffeomorphisms, with independent corner models for pulse and angle.

The third consumer obtains one family of continuous linear equivalences and one total-space diffeomorphism before introducing any curve or reading. The explicit witness and its inverse act on arbitrary real-parameter curves by that family and its inverse, retaining the original base point. For every smooth scalar observable on the native fixed kernel, the reading along a moved curve is smooth and equals evaluation of the actual material pullback lift. Evaluation after an inverse/forward round trip agrees with the original material reading, pointwise even for an arbitrary input curve. This last equality uses the inverse of the same selected diffeomorphism.

## Strict reader history

Before the first Lean process started, a private snapshot write encountered a full workspace. No Lean result arose from that prelaunch exception. The original source remained intact. After losslessly archiving private historical reader objects, the runner wrote a fresh complete snapshot before launching Lean under the shared build lock.

| Lean run | Outcome used by this audit |
|---|---|
| 01 | Exit 1. The reader lacked explicit ambient pullback bundle instances. The open unit-interval notation also conflicted with a local model binder. |
| 02 | Exit 1. The general ambient smoothness criterion and the full original-order curve and reading test elaborated. The order-change consumer's local kernel-family declarations failed. |
| 03 | Exit 1. The reader needed the actual kernel total-space topology when unpacking the order-change equivalence. Lean's error-recovery axiom appeared only in the failed output. |
| 04 | Exit 1. Quotation checking rejected product field projections in a locally notated anonymous proof of surjectivity. |
| 05 | Exit 0. Both kernel atlas instances and the named surjectivity proof elaborate. All 15 queried declarations have the three standard axioms. |

The frozen reader is `ChecksMaterialComparison.lean` at SHA-256 `1b2acda4f38ab9a3c3e7aebe86fd2c46775de7fab3aa6df4c8ed580f62c64be0`. The source and object for each of the four imports, and the reader source, had identical hashes before and after the successful compile. The runner used the pinned Lean executable with `-j1 -DwarningAsError=true`. The output object has SHA-256 `02a5c7a44ccbb6a3d53d191566c7cdcad2e688fb9bbf3a9d31d266a57f3d1eb6`. The independent checker matched the full set of qualified names from the native output against the public declarations in the four producer sources and the reader. For each of the 15, native Lean reported exactly `[propext, Classical.choice, Quot.sound]`.

The successful receipt is `verification/checks-material-comparison-independent-05.json` at SHA-256 `d358b781b07f34adab30583a9497455b2bba86cd7f4efa80f3b3041ff6736c61`. Its raw output has SHA-256 `af69b76c6fd9f13e1f312fc109d35a0820807a929d852adadca2ac0954069ed6`. For each of runs 01 through 05 the numbered JSON and log are in `verification/checks-material-comparison-independent-NN.{json,log}`. The original input bytes are in `verification/attempt-sources/ChecksMaterialComparison-NN.lean` and match that run's source hash. The earlier prelaunch event has its own `verification/checks-material-comparison-prelaunch-enospc.json`.

### Native query names

- `CriticalEmbedding.NewBatch05.iteratedMaterialKernelPullback_param_contMDiff_iff`
- `CriticalEmbedding.NewBatch05.iteratedMaterialKernelPullbackDiffeomorph`
- `CriticalEmbedding.NewBatch05.iteratedMaterialKernelPullbackDiffeomorph_apply`
- `CriticalEmbedding.NewBatch05.iteratedMaterialKernelPullbackDiffeomorph_symm_apply`
- `CriticalEmbedding.NewBatch05.exists_fixed_material_kernel_comparison`
- `CriticalEmbedding.NewBatch05.materialOrderAmbientDiffeomorph`
- `CriticalEmbedding.NewBatch05.materialOrderAmbientDiffeomorph_apply`
- `CriticalEmbedding.NewBatch05.materialOrderAmbientDiffeomorph_symm_apply`
- `CriticalEmbedding.NewBatch05.materialOrderKernelDiffeomorph`
- `CriticalEmbedding.NewBatch05.materialOrderKernelDiffeomorph_apply`
- `CriticalEmbedding.NewBatch05.materialOrderKernelDiffeomorph_symm_apply`
- `CriticalEmbedding.NewBatch05.exists_original_material_kernel_comparison`
- `CriticalEmbedding.NewBatch05.ChecksMaterialComparison.iterated_material_kernel_curve_iff_ambient`
- `CriticalEmbedding.NewBatch05.ChecksMaterialComparison.material_order_commutes_with_kernel_inclusion`
- `CriticalEmbedding.NewBatch05.ChecksMaterialComparison.original_material_curves_and_reading`

## Manuscript boundary

These comparison theorems take a given smooth fiberwise onto held row. TeX 1546 still requires a smooth epimorphism from the fixed material kernel to the manuscript bundle $E$. Transport through the comparison can use such a map once it is constructed. The later projection, uniform surjectivity and angular approximation steps also require their own proofs. The general scalar observables used to test evaluation here include zero. A successful result about a transported observable supplies no rank estimate for those later steps. The global prescribed-metric embedding theorem remains open.
